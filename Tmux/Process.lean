module

public import Tmux.Error
public import Std.Sync.CancellationToken
import Std.Async.Timer

/-! Cancellable client requests with concurrent binary pipe readers. -/

public section
namespace Tmux

/-- A shared cancellation signal. Cancellation never rolls back a tmux command. -/
structure CancelToken where
  /-- Gives each new token a fresh signal shared by every copy. -/
  private mk ::
  /-- Shared across copies of the token so a waiting operation can observe cancellation. -/
  private inner : Std.CancellationToken

/-- Allocate an independent, initially clear signal. -/
def CancelToken.new : BaseIO CancelToken := do return ⟨← Std.CancellationToken.new⟩

/-- Signal cancellation to all operations using this token. -/
def CancelToken.cancel (token : CancelToken) : BaseIO Unit := token.inner.cancel

/-- Check the signal without clearing it. -/
def CancelToken.isCancelled (token : CancelToken) : BaseIO Bool := token.inner.isCancelled

/-- Limits for one request, including queued work, qualification, IO and retries. -/
structure RequestOptions where
  /-- Milliseconds until the result becomes overdue. -/
  timeoutMs : Nat := 5000
  /-- Optional signal shared by multiple requests. -/
  cancel : Option CancelToken := none
  /-- Maximum number of stdout bytes per subprocess. -/
  stdoutLimit : Nat := 8 * 1024 * 1024
  /-- Limit on retained diagnostic bytes. -/
  stderrLimit : Nat := 8192

namespace Internal

/-- Expose the underlying selector so internal waits wake immediately on cancellation. -/
def CancelToken.selector (token : CancelToken) : Std.Async.Selector Unit :=
  token.inner.selector

/-- Level-triggered broadcast gate waking async waiters without polling. -/
structure Gate where
  /-- Pending selector waiters notified on broadcast. -/
  private waiters : Std.Mutex (Std.Queue (Std.Async.Waiter Unit))

/-- Allocate an empty {name}`Gate`. -/
def Gate.new : BaseIO Gate := do
  return ⟨← Std.Mutex.new ∅⟩

/-- Wake every waiter currently registered on this gate. -/
def Gate.broadcast (g : Gate) : BaseIO Unit := do
  let queue ← g.waiters.atomically do
    let q ← get
    set (∅ : Std.Queue (Std.Async.Waiter Unit))
    return q
  for w in queue.toArray do
    discard <| w.race (return ()) (fun promise => promise.resolve (.ok ()))

/-- Selector that wakes when {lit}`ready` holds or {name}`Gate.broadcast` fires. -/
def Gate.selector (g : Gate) (ready : BaseIO Bool) : Std.Async.Selector Unit where
  tryFn := do
    if ← ready then return some () else return none
  registerFn waiter := do
    let enqueued ← g.waiters.atomically do
      if ← waiter.checkFinished then return false
      modify (·.enqueue waiter)
      return true
    if enqueued then
      if ← ready then
        discard <| waiter.race (return ()) (fun promise => promise.resolve (.ok ()))
  unregisterFn := do
    g.waiters.atomically do
      let q ← get
      set (← q.filterM fun w => return !(← w.checkFinished))

/-- Wait until {lit}`ready` holds, {name}`Gate.broadcast` fires, {lit}`cancel` triggers, or
a bounded slice before {lit}`untilMs` elapses so {name}`IO.checkCanceled` is observed promptly. -/
def awaitGate (g : Gate) (ready : BaseIO Bool) (untilMs : Nat)
    (cancel : Option CancelToken := none) : BaseIO Unit := do
  if ← ready then return
  let now ← IO.monoMsNow
  if now ≥ untilMs then return
  let sliceMs := min (untilMs - now) 50
  let action : Std.Async.Async Unit := do
    let timer ← Std.Async.Selector.sleep (Std.Time.Millisecond.Offset.ofNat sliceMs)
    let mut cases : Array (Std.Async.Selectable Unit) := #[
      .case (g.selector ready) (fun () => pure ()),
      .case timer (fun () => pure ())
    ]
    if let some tok := cancel then
      cases := cases.push (.case (CancelToken.selector tok) (fun () => pure ()))
    Std.Async.Selectable.one cases
  match ← action.toIO.toBaseIO with
  | .ok task => let _ := task.get
  | .error _ => pure ()

/-- Wait up to {lit}`ms` milliseconds (clamped to {lit}`untilMs`) via an async timer, waking
immediately on {name}`CancelToken` cancellation. -/
def pause (untilMs ms : Nat) (cancel : Option CancelToken := none) : BaseIO Unit := do
  let now ← IO.monoMsNow
  if now ≥ untilMs then return
  let waitMs := min ms (untilMs - now)
  if waitMs == 0 then return
  let action : Std.Async.Async Unit := do
    let timer ← Std.Async.Selector.sleep (Std.Time.Millisecond.Offset.ofNat waitMs)
    match cancel with
    | some tok =>
      Std.Async.Selectable.one #[
        .case (CancelToken.selector tok) (fun () => pure ()),
        .case timer (fun () => pure ())
      ]
    | none =>
      Std.Async.Selectable.one #[.case timer (fun () => pure ())]
  match ← action.toIO.toBaseIO with
  | .ok task => let _ := task.get
  | .error _ => pure ()

/-- Non-polling mutual exclusion combining {name}`Std.BaseMutex` with {name}`Gate`. -/
structure AsyncLock where
  /-- Underlying non-blocking mutex acquired via {name}`Std.BaseMutex.tryLock`. -/
  private mutex : Std.BaseMutex
  /-- Advisory held flag checked by {name}`Gate.selector` before sleeping. -/
  private held : IO.Ref Bool
  /-- Broadcast on unlock so waiting operations wake immediately. -/
  private gate : Gate

/-- Allocate an unlocked {name}`AsyncLock`. -/
def AsyncLock.new : BaseIO AsyncLock := do
  return ⟨← Std.BaseMutex.new, ← IO.mkRef false, ← Gate.new⟩

/-- Absolute monotonic budget shared by the stages of one operation. -/
structure Budget extends RequestOptions where
  /-- End in milliseconds on the runtime's monotonic clock. -/
  untilMs : Nat

/-- Start the clock once, before validation. -/
def budget (opts : RequestOptions) : BaseIO Budget := do
  return { opts with untilMs := (← IO.monoMsNow) + opts.timeoutMs }

/-- Observe a deadline or cancellation without consuming either. -/
def Budget.interruption (b : Budget) (f : Failure) : BaseIO (Option Error) := do
  let signalled ← b.cancel.mapM CancelToken.isCancelled
  if (← IO.checkCanceled) || signalled.getD false then
    return some (.cancelled f)
  if (← IO.monoMsNow) ≥ b.untilMs then return some (.deadline f)
  return none

/-- Stop at a boundary before creating another effect. -/
def Budget.check (b : Budget) (verb : String) (stage := Stage.prepare) : TmuxIO Unit := do
  if let some e ← b.interruption { command := verb, stage } then throw e

/-- Serialize dependent operations without an unbounded wait on the lock. -/
def Budget.locked (b : Budget) (lock : AsyncLock) (verb : String)
    (body : TmuxIO α) : TmuxIO α := do
  let free : BaseIO Bool := do return !(← lock.held.get)
  repeat
    b.check verb
    if ← lock.mutex.tryLock then
      lock.held.set true
      break
    awaitGate lock.gate free b.untilMs b.cancel
  try body finally
    lock.held.set false
    lock.mutex.unlock
    lock.gate.broadcast

/-- Complete process output at a byte boundary. -/
structure Output where
  /-- Collected exit code. -/
  status : UInt32
  /-- Complete standard output. -/
  stdout : ByteArray
  /-- Complete standard error. -/
  stderr : ByteArray

/-- Quarantine inherited server selectors when an endpoint is supplied. -/
def isolatedEnv : Array (String × Option String) :=
  #["TMUX", "TMUX_PANE", "LIBTMUX_SOCKET", "LIBTMUX_SOCKET_PATH",
    "LIBTMUX_SOCKET_NAME"].map (·, none)

/--
Keep at most the requested byte count but continue draining until the supervisor closes the pipe.
-/
private def drain (handle : IO.FS.Handle) (limit : Nat) (excess : IO.Ref Bool)
    (waitGate : Gate) : IO ByteArray := do
  let mut kept := ByteArray.empty
  repeat
    let chunk ← handle.read 16384
    if chunk.isEmpty then break
    let left := limit - kept.size
    if chunk.size > left then
      excess.set true
      waitGate.broadcast
    if left > 0 then kept := kept ++ chunk.extract 0 (min left chunk.size)
  return kept

/-- Standard streams for a supervised process client. -/
abbrev Pipes : IO.Process.StdioConfig :=
  { stdin := .null, stdout := .piped, stderr := .piped }

/-- Signal {lit}`done` and wake {lit}`waitGate` inside the worker task before it completes. -/
private def spawnTracked (done : IO.Ref Bool) (waitGate : Gate) (action : IO α) :
    BaseIO (Task (Except IO.Error α)) :=
  IO.asTask (try action finally done.set true; waitGate.broadcast) .dedicated

/-- Collect both reader results and the direct child's exit within the cleanup deadline. -/
private def harvest (child : IO.Process.Child Pipes) (out err : Task (Except IO.Error ByteArray))
    (outDone errDone exitDone : IO.Ref Bool) (waitGate : Gate) (untilMs : Nat)
    (existingExit : Option (Task (Except IO.Error UInt32)) := none) : TmuxIO Output := do
  let exitTask ← IO.mkRef existingExit
  let ready : BaseIO Bool := do
    if !((← outDone.get) && (← errDone.get)) then return false
    match ← exitTask.get with
    | none => return true
    | some _ => return (← exitDone.get)
  repeat
    if (← outDone.get) && (← errDone.get) then
      match ← exitTask.get with
      | some t =>
        if ← exitDone.get then
          let status ← TmuxIO.ofIO (IO.ofExcept t.get)
          return ⟨status, ← TmuxIO.ofIO (IO.ofExcept out.get), ← TmuxIO.ofIO (IO.ofExcept err.get)⟩
      | none =>
        if let some status ← TmuxIO.ofIO child.tryWait then
          return ⟨status, ← TmuxIO.ofIO (IO.ofExcept out.get), ← TmuxIO.ofIO (IO.ofExcept err.get)⟩
        let t ← spawnTracked exitDone waitGate child.wait
        exitTask.set (some t)
        continue
    if (← IO.monoMsNow) ≥ untilMs then
      throw (.cleanup none #["client group did not finish before cleanup deadline"])
    awaitGate waitGate ready untilMs
  throw (.protocol "client has no exit status")

/-- Run an argv client. Leave the process leader unreaped until the pipes close so
its process group remains owned even when a grandchild holds a pipe. -/
def run (exe : String) (args : Array String) (verb : String) (b : Budget)
    (effect := false) (stage := Stage.dispatch) : TmuxIO Output := do
  if exe.isEmpty || exe.contains '\x00' || args.any (·.contains '\x00') then
    throw (.invalid "empty executable or NUL in process arguments")
  b.check verb stage
  let child : IO.Process.Child Pipes ← IO.toEIO (fun e => .launch verb e.toString)
    (IO.Process.spawn { Pipes with cmd := exe, args, setsid := true, env := isolatedEnv })
  let excess ← IO.mkRef false
  let waitGate ← Gate.new
  let outDone ← IO.mkRef false
  let errDone ← IO.mkRef false
  let exitDone ← IO.mkRef false
  let out ← spawnTracked outDone waitGate (drain child.stdout b.stdoutLimit excess waitGate)
  let err ← spawnTracked errDone waitGate (drain child.stderr b.stderrLimit excess waitGate)
  let f : Failure := { command := verb, stage, uncertain := effect }
  let exitTask ← IO.mkRef (none : Option (Task (Except IO.Error UInt32)))
  let ready : BaseIO Bool := do
    if ← excess.get then return true
    if (← outDone.get) && (← errDone.get) then
      match ← exitTask.get with
      | none => return true
      | some _ => return (← exitDone.get)
    return false
  repeat
    let stop ← b.interruption f
    if stop.isSome || (← excess.get) then
      -- No wait or tryWait has consumed the PID while pipes remain open. Kill the group.
      let cause := stop.getD (.overflow f)
      let currentExit ← exitTask.get
      let killed ← match currentExit with
        | some _ =>
          if ← exitDone.get then pure (Except.ok ()) else child.kill.toBaseIO
        | none => child.kill.toBaseIO
      let result ← (harvest child out err outDone errDone exitDone waitGate
        ((← IO.monoMsNow) + 1500) currentExit).toBaseIO
      match result with
      | .error cleanup =>
        let issues := if killed.isOk then #[] else #["failed to signal client group"]
        throw (.cleanup (some cause) (issues.push (toString cleanup)))
      | .ok o =>
        let info := { f with exitCode := some o.status, stderr := o.stderr }
        match cause with
        | .deadline _ => throw (.deadline info)
        | .cancelled _ => throw (.cancelled info)
        | _ => throw (.overflow info)
    if (← outDone.get) && (← errDone.get) then
      let doneStatus ← match ← exitTask.get with
        | some t =>
          if ← exitDone.get then pure (some (← TmuxIO.ofIO (IO.ofExcept t.get)))
          else pure none
        | none =>
          match ← TmuxIO.ofIO child.tryWait with
          | some s => pure (some s)
          | none =>
            let t ← spawnTracked exitDone waitGate child.wait
            exitTask.set (some t)
            pure none
      if let some status := doneStatus then
        if ← excess.get then
          let diagnostic := err.get.toOption.getD ByteArray.empty
          throw (.overflow { f with exitCode := some status, stderr := diagnostic })
        match out.get, err.get with
        | .ok stdout, .ok stderr => return ⟨status, stdout, stderr⟩
        | _, _ => throw (.uncertain { f with exitCode := some status } "pipe read failed")
    awaitGate waitGate ready b.untilMs b.cancel
  throw (.protocol "client did not return")

end Internal
end Tmux
