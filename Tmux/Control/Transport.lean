module

public import Tmux.Control.Channel

/-! Subprocess lifetime and one-command dispatch. The reader never waits on an
application request. After dispatch an interruption abandons the entire attachment,
so another caller cannot accidentally consume the interrupted request's reply. -/

namespace Tmux.Internal.Channel
open Tmux.Control

/-- Limits a line before allocation. Lean 4.36's binary read fills its requested count. -/
private def pump (c : Shared) (h : IO.FS.Handle) : IO Unit := do
  let limit := c.options.request.stdoutLimit
  let mut line := ByteArray.empty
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
      line := .empty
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

/-- Only the enclosing scope retains the process and the two dedicated blocking readers. -/
public structure Running where
  /-- Deleting the input handle in this channel sends EOF to the client. -/
  channel : Shared
  /-- The child owns its group and has no remaining reference to the input handle. -/
  child : Child
  /-- Completes when the protocol ends or an unrecoverable parser error occurs. -/
  output : Task Unit
  /-- Collects the bounded diagnostics independently of stdout. -/
  errors : Task ByteArray

/--
After {name}`IO.Process.Child.takeStdin` the Lean 4.36 Unix child retains the PID but loses
the group flag. Address the owned process group explicitly while its leader is unreaped.
A fresh task keeps a caller's cancellation from also cancelling the cleanup command.
-/
private def stopGroup (pid : UInt32) : IO Unit := do
  let task ← BaseIO.asTask (do
    let b ← budget { timeoutMs := 750 }
    let args := #["-KILL", "--", "-" ++ toString pid]
    (run "/bin/kill" args "stop control" b false .cleanup).toBaseIO) .dedicated
  let result ← IO.ofExcept task.get
  unless result.status == 0 do throw (IO.userError "failed to signal control group")

/-- Starts both pipe readers before the client can be exposed or receive a subscription. -/
public def start (exe : String) (args : Array String) (opts : Options) (id : SessionId) :
    TmuxIO Running := do
  let config := { Pipes with stdin := IO.Process.Stdio.piped }
  let proc ← IO.toEIO (fun e => .launch "attach-session" e.toString)
    (IO.Process.spawn { config with cmd := exe, args, env := isolatedEnv, setsid := true })
  let (input, child) ← TmuxIO.ofIO proc.takeStdin
  let state ← Std.Mutex.new { input := some input, interrupt := some (stopGroup child.pid) : State }
  let c : Shared := ⟨opts, id, state, ← Std.BaseMutex.new⟩
  let out ← BaseIO.asTask (reader c (pump c child.stdout) ()) .dedicated
  let err ← BaseIO.asTask (reader c (diagnostics c child.stderr) .empty) .dedicated
  return ⟨c, child, out, err⟩

/-- Waits for both drains before reaping the leader, keeping the child group identifiable. -/
private def collect (run : Running) (untilMs : Nat) : IO (Option UInt32) := do
  repeat
    if (← IO.hasFinished run.output) && (← IO.hasFinished run.errors) then
      if let some status ← run.child.tryWait then return some status
    if (← IO.monoMsNow) ≥ untilMs then return none
    IO.sleep 2
  return none

/-- A failed or lost reply does not prevent collection of the body, stderr and exit status. -/
public def shutdown (run : Running) (body : Except Error α) : BaseIO (Report α) := do
  let (failure, sawError) ← run.channel.state.atomically do
    let s ← get
    set { s with
      input := none, interrupt := none, closing := true
      events := ∅, count := 0, bytes := 0 }
    return (s.terminal, s.sawError)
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
  let stderr := if ← IO.hasFinished run.errors then run.errors.get else .empty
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
  repeat
    checkTime c b f
    if let some reply ← takeReply c f then return ← checked reply b f
    IO.sleep 1
  throw (.protocol "control request lost its response")

/-- Reserves the reply before writing. A pipe write itself can block under backpressure. -/
private def write (c : Shared) (b : Budget) (f : Failure) (data : ByteArray)
    (notice : Option String) : TmuxIO Unit := do
  let send ← c.state.atomically do
    let s ← get
    -- This caller has no bytes on the wire. The previous writer owns the terminal cause.
    if s.closing || s.terminal.isSome then throw Error.closed
    let some input := s.input | throw Error.closed
    if s.pending.isSome || s.reply.isSome then throw (.protocol "control reply slot is occupied")
    set { s with pending := some { notice } }
    IO.asTask (do input.write data; input.flush) .dedicated
  repeat
    checkTime c b f
    if ← IO.hasFinished send then
      if let .error e := send.get then
        let error := lost f (.io e.toString)
        fail c error
        throw error
      return
    IO.sleep 1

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
