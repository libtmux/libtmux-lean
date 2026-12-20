module

public import Tmux.Control.Channel

/-! Subprocess lifetime and one-command dispatch. The reader never waits on an
application request. After dispatch an interruption abandons the entire attachment,
so another caller cannot accidentally consume the interrupted request's reply. -/

namespace Tmux.Internal.Channel
open Tmux.Control

/-- Limits a line before allocation. Lean 4.37's binary read fills its requested count. -/
private def pump (c : Shared) (h : IO.FS.Handle) : IO Unit := do
  let limit := c.options.request.stdoutLimit
  -- Read 1 byte at a time: Handle.getLine replaces non-UTF-8 with U+FFFD,
  -- and Handle.read N blocks for N bytes or EOF in Lean 4.37.
  let mut line := ByteArray.emptyWithCapacity 256
  let mut decoder : Decoder := {}
  repeat
    let part ← h.read 1
    let some b := part[0]? | do
      match decoder.finish line with
      | .error e => fail c e
      | .ok () => fail c .closed
      return
    if b != 10 then
      if line.size ≥ limit then
        fail c (.overflow { command := "control line", stage := .response })
        return
      line := line.push b
      continue
    match decoder.step line limit with
    | .error e =>
      fail c e
      return
    | .ok (next, frame) =>
      line := .emptyWithCapacity 256
      decoder := next
      if let some item := frame then
        unless ← receive c item do return
        if item matches .event (.exit _) then
          fail c .closed false
          return

/-- Bounds retained diagnostics even if the child writes stderr without a final LF. -/
private def diagnostics (c : Shared) (h : IO.FS.Handle) : IO ByteArray := do
  let limit := c.options.request.stderrLimit
  let mut data := ByteArray.empty
  repeat
    let left := limit - data.size
    let bytes ← h.read (min (left + 1) 4096).toUSize
    if bytes.isEmpty then break
    data := data ++ bytes.extract 0 (min left bytes.size)
    if bytes.size > left then
      fail c (.overflow { command := "control stderr", stage := .response })
      break
  return data

/-- Immediately invalidates a broken stream and retains the other pipe for shutdown. -/
private def reader (c : Shared) (action : IO α) (fallback : α) : BaseIO α := do
  match ← action.toBaseIO with
  | .ok value => return value
  | .error e =>
    fail c (.io e.toString)
    return fallback

/-- Drains queued control writes on a single persistent task, owning stdin until closed. -/
private def writerLoop (input : IO.FS.Handle)
    (queue : Std.CloseableChannel (ByteArray × IO.Promise (Except IO.Error Unit)))
    (gate : Gate) : BaseIO Unit := do
  for (data, ack) in queue.sync do
    let res ← (do input.write data; input.flush : IO Unit).toBaseIO
    ack.resolve res
    gate.broadcast
    if !res.isOk then break
  discard <| queue.close.toBaseIO
  repeat
    match ← queue.tryRecv with
    | some (_, ack) =>
      ack.resolve (.error (.userError "control stdin closed"))
      gate.broadcast
    | none => break

/-- Only the enclosing scope retains the process, persistent writer and two blocking readers. -/
public structure Running where
  /-- Shared channel state and queues. -/
  channel : Shared
  /-- The child owns its group and has no remaining reference to the input handle. -/
  child : Child
  /-- Single persistent task draining queued writes and closing stdin when stopped. -/
  writer : Task Unit
  /-- Completes when the protocol ends or an unrecoverable parser error occurs. -/
  output : Task Unit
  /-- Collects the bounded diagnostics independently of stdout. -/
  errors : Task ByteArray
  /-- Broadcast when writer, output, errors or exit collection finishes. -/
  doneGate : Gate
  /-- Lazily spawned exit reaper started only after both pipe drains and writer finish. -/
  exitTask : IO.Ref (Option (Task (Except IO.Error UInt32)))
  /-- Tracks completion of the persistent writer loop without spawning a second task. -/
  writerDone : IO.Ref Bool
  /-- Tracks completion of the control output pump without spawning a second task. -/
  outputDone : IO.Ref Bool
  /-- Tracks completion of the stderr diagnostic drain without spawning a second task. -/
  errorsDone : IO.Ref Bool
  /-- Tracks completion of the child exit reaper task without spawning a second task. -/
  exitDone : IO.Ref Bool

/--
After {name}`IO.Process.Child.takeStdin` the Lean 4.37 Unix child retains the PID but loses
the group flag. Address the owned process group explicitly while its leader is unreaped.
A fresh task keeps a caller's cancellation from also cancelling the cleanup command.
-/
private def stopGroup (pid : UInt32) : IO Unit := do
  let task ← BaseIO.asTask (do
    let b ← budget { timeout := 750 }
    let args := #["-KILL", "--", "-" ++ toString pid]
    (run "kill" args "stop control" b false .cleanup).toBaseIO) .dedicated
  let result ← IO.ofExcept task.get
  unless result.status == 0 do throw (IO.userError "failed to signal control group")

/-- Starts the persistent writer and both pipe readers before exposing the client. -/
public def start (exe : String) (args : Array String) (opts : Options) (id : SessionId) :
    TmuxIO Running := do
  let config := { Pipes with stdin := IO.Process.Stdio.piped }
  let proc ← IO.toEIO (fun e => .launch "attach-session" e.toString)
    (IO.Process.spawn { config with cmd := exe, args, env := isolatedEnv, setsid := true })
  let (input, child) ← TmuxIO.ofIO proc.takeStdin
  let writeQueue ← Std.CloseableChannel.new
  let gate ← Gate.new
  let state ← Std.Mutex.new { interrupt := some (stopGroup child.pid) : State }
  let c : Shared := ⟨opts, id, state, ← AsyncLock.new, gate, writeQueue⟩
  let doneGate ← Gate.new
  let writerDone ← IO.mkRef false
  let outputDone ← IO.mkRef false
  let errorsDone ← IO.mkRef false
  let exitDone ← IO.mkRef false
  let writer ← BaseIO.asTask (do
    try writerLoop input writeQueue gate
    finally
      writerDone.set true
      doneGate.broadcast) .dedicated
  let out ← BaseIO.asTask (do
    try reader c (pump c child.stdout) ()
    finally
      outputDone.set true
      doneGate.broadcast) .dedicated
  let err ← BaseIO.asTask (do
    try reader c (diagnostics c child.stderr) .empty
    finally
      errorsDone.set true
      doneGate.broadcast) .dedicated
  return ⟨c, child, writer, out, err, doneGate, ← IO.mkRef none,
    writerDone, outputDone, errorsDone, exitDone⟩

/-- Waits for drains and writer before reaping the leader, keeping the group identifiable. -/
private def collect (run : Running) (untilMs : Nat) : IO (Option UInt32) := do
  let ready : BaseIO Bool := do
    if !((← run.outputDone.get) && (← run.errorsDone.get) && (← run.writerDone.get)) then
      return false
    match ← run.exitTask.get with
    | none => return true
    | some _ => run.exitDone.get
  repeat
    if (← run.outputDone.get) && (← run.errorsDone.get) && (← run.writerDone.get) then
      match ← run.exitTask.get with
      | some t =>
        if ← run.exitDone.get then return some (← IO.ofExcept t.get)
      | none =>
        if let some status ← run.child.tryWait then return some status
        let t ← IO.asTask (do
          try run.child.wait
          finally
            run.exitDone.set true
            run.doneGate.broadcast) .dedicated
        run.exitTask.set (some t)
        continue
    if (← IO.monoMsNow) ≥ untilMs then return none
    awaitGate run.doneGate ready untilMs
  return none

/-- A failed or lost reply does not prevent collection of the body, stderr and exit status. -/
public def shutdown (run : Running) (body : Except Error α) : BaseIO (Report α) := do
  let (failure, sawError, stopping) ← run.channel.state.atomically do
    let s ← get
    set { s with
      interrupt := none, stopping := none, closing := true
      events := ∅, count := 0, bytes := 0 }
    discard <| run.channel.writeQueue.close.toBaseIO
    return (s.terminal, s.sawError, s.stopping)
  run.channel.gate.broadcast
  -- Join any in-flight stopGroup before collect can reap the child PID.
  if let some task := stopping then let _ := task.get
  let mut issues := #[]
  let mut status := none
  match ← (collect run ((← IO.monoMsNow) + 750)).toBaseIO with
  | .error e => issues := issues.push e.toString
  | .ok code => status := code
  if status.isNone then
    issues := issues.push "control client did not finish after EOF"
    if let .error e ← (stopGroup run.child.pid).toBaseIO then issues := issues.push e.toString
    match ← (collect run ((← IO.monoMsNow) + 1500)).toBaseIO with
    | .ok (some code) => status := some code
    | _ => issues := issues.push "control client group did not finish after termination"
  if let some code := status then
    if code != 0 && !(sawError && code == 1) && failure.isNone then
      issues := issues.push s!"control client exited with {code}"
  if ← run.writerDone.get then let _ := run.writer.get
  if ← run.outputDone.get then let _ := run.output.get
  let stderr := if ← run.errorsDone.get then run.errors.get else .empty
  return { body, exitCode := status, stderr, terminal := failure, cleanup := issues }

/-- A pending effect that loses framing may have succeeded even when the cause is known. -/
private def lost (f : Failure) (e : Error) : Error :=
  match e with
  | .overflow _ => .overflow f
  | .cancelled _ => .cancelled f
  | .deadline _ => .deadline f
  | _ => if f.uncertain then .uncertain f (toString e) else e

/-- A guarded error rejects one request and leaves the reply slot usable. -/
private def checked (block : Block) (b : Budget) (f : Failure) : TmuxIO Block := do
  if block.body.size > b.stdoutLimit then throw (.overflow { f with stage := .response })
  unless block.ok do
    throw (.command { f with
      stage := .response, uncertain := false
      stderr := block.body.extract 0 b.stderrLimit })
  return block

/-- Transfers a complete receipt to its single owner, even if a later notification failed. -/
private def takeReply (c : Shared) (f : Failure) : TmuxIO (Option Block) :=
  c.state.atomically do
    let s ← get
    if s.closing then throw (lost f .closed)
    if let some block := s.reply then
      set { s with reply := none }
      return some block
    if let some e := s.terminal then throw (lost f e)
    return none

/-- Abandons this client on interruption after dispatch. The next request needs a new scope. -/
private def checkTime (c : Shared) (b : Budget) (f : Failure) : TmuxIO Unit := do
  if let some stopped ← b.interruption f then
    fail c stopped
    throw stopped

/-- The initial attachment also occupies a slot, with no stdin write. -/
public def waitReply (c : Shared) (b : Budget) (f : Failure) : TmuxIO Block := do
  let ready : BaseIO Bool := c.state.atomically do
    let s ← get
    return s.closing || s.reply.isSome || s.terminal.isSome
  repeat
    checkTime c b f
    if let some reply ← takeReply c f then return ← checked reply b f
    awaitGate c.gate ready b.untilMs b.cancel
  throw (.protocol "control request lost its response")

/-- Reserves the reply before queueing a write on the persistent writer task. -/
private def write (c : Shared) (b : Budget) (f : Failure) (data : ByteArray)
    (notice : Option String) : TmuxIO Unit := do
  let ack ← IO.Promise.new
  let sent ← c.state.atomically do
    let s ← get
    -- This caller has no bytes on the wire. The previous writer owns the terminal cause.
    if s.closing || s.terminal.isSome then throw Error.closed
    if s.pending.isSome || s.reply.isSome then throw (.protocol "control reply slot is occupied")
    set { s with pending := some { notice } }
    c.writeQueue.trySend (data, ack)
  unless sent do
    let error := lost f Error.closed
    fail c error
    throw error
  let ready : BaseIO Bool := do
    if ← ack.isResolved then return true
    c.state.atomically do
      let s ← get
      return s.closing || s.terminal.isSome
  repeat
    checkTime c b f
    if let some term ← (c.state.atomically do
        let s ← get
        if let some e := s.terminal then return some (lost f e)
        if s.closing then return some (lost f .closed)
        return none) then
      throw term
    if ← ack.isResolved then
      match ack.result?.get with
      | some (.ok ()) => return
      | some (.error e) =>
        let error := lost f (.io e.toString)
        fail c error
        throw error
      | none =>
        let error := lost f (.io "control writer closed")
        fail c error
        throw error
    awaitGate c.gate ready b.untilMs b.cancel

/-- Runs one line at a time, bounding queued requests before they wait on the writer. -/
public def exchange (c : Shared) (b : Budget) (f : Failure) (args : Array String)
    (notice : Option String := none) : TmuxIO Block := do
  b.check f.command
  let line ← TmuxIO.ofExcept (encodeLine args)
  c.state.atomically do
    let s ← get
    if s.closing || s.terminal.isSome then throw Error.closed
    unless s.requests < c.options.maxRequests do
      throw (.overflow { f with stage := .prepare, uncertain := false })
    set { s with requests := s.requests + 1 }
  try
    b.locked c.writer f.command do
      b.check f.command
      write c b f line notice
      waitReply c b f
  finally
    c.state.atomically do modify fun s => { s with requests := s.requests - 1 }

end Tmux.Internal.Channel
