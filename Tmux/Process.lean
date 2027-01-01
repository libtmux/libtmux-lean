module

public import Tmux.Error
public import Std.Sync.CancellationToken
public import Std.Time.Time.Unit.Millisecond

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
  /-- Duration until the result becomes overdue (clamped at zero when negative). -/
  timeout : Std.Time.Millisecond.Offset := 5000
  /-- Optional signal shared by multiple requests. -/
  cancel : Option CancelToken := none
  /-- Maximum number of stdout bytes per subprocess. -/
  stdoutLimit : Nat := 8 * 1024 * 1024
  /-- Limit on retained diagnostic bytes. -/
  stderrLimit : Nat := 8192

namespace Internal

/-- Lightweight monotonic-epoch wakeup gate without libuv timers or {lit}`Selectable.one`. -/
structure Gate where
  /-- Incremented on each broadcast so waiters detect state changes without losing signals. -/
  private epoch : IO.Ref Nat

/-- Allocate an empty {name}`Gate`. -/
def Gate.new : BaseIO Gate := do
  return ⟨← IO.mkRef 0⟩

/-- Advance the gate epoch so active waiters observe the wakeup on their next check. -/
def Gate.broadcast (g : Gate) : BaseIO Unit :=
  g.epoch.modify (· + 1)

/-- Sleep up to {lit}`ms` milliseconds (clamped to {lit}`untilMs`) without invoking libuv timers,
waking on {name}`CancelToken` or {name}`IO.checkCanceled` within the sleep slice. -/
def pause (untilMs ms : Nat) (cancel : Option CancelToken := none) : BaseIO Unit := do
  let mut remaining := min ms (untilMs - (← IO.monoMsNow))
  while remaining > 0 do
    if ← IO.checkCanceled then return
    if let some tok := cancel then
      if ← tok.isCancelled then return
    let step := if cancel.isSome then min remaining 2 else min remaining 10
    IO.sleep step.toUInt32
    let now ← IO.monoMsNow
    if now ≥ untilMs then return
    remaining := min (untilMs - now) (remaining - min remaining step)

/-- Wait until {lit}`ready` holds, {name}`Gate.broadcast` fires, {lit}`cancel` triggers,
{name}`IO.checkCanceled` becomes true, or {lit}`untilMs` elapses. Avoids libuv timer
teardown races during process exit. -/
def awaitGate (g : Gate) (ready : BaseIO Bool) (untilMs : Nat)
    (cancel : Option CancelToken := none) : BaseIO Unit := do
  let startEpoch ← g.epoch.get
  if ← ready then return
  let mut step : Nat := 1
  repeat
    if (← g.epoch.get) != startEpoch then return
    if ← ready then return
    if ← IO.checkCanceled then return
    if let some tok := cancel then
      if ← tok.isCancelled then return
    let now ← IO.monoMsNow
    if now ≥ untilMs then return
    let slice := min step (untilMs - now)
    IO.sleep slice.toUInt32
    step := min (step * 2) 5

/-- Mutual exclusion combining {name}`Std.BaseMutex` with {name}`Gate`. -/
structure AsyncLock where
  /-- Underlying non-blocking mutex acquired via {name}`Std.BaseMutex.tryLock`. -/
  private mutex : Std.BaseMutex
  /-- Advisory held flag checked before sleeping. -/
  private held : IO.Ref Bool
  /-- Broadcast on unlock so waiting operations observe release on their next check. -/
  private gate : Gate

/-- Allocate an unlocked {name}`AsyncLock`. -/
def AsyncLock.new : BaseIO AsyncLock := do
  return ⟨← Std.BaseMutex.new, ← IO.mkRef false, ← Gate.new⟩

/-- Absolute monotonic budget shared by the stages of one operation. -/
structure Budget extends RequestOptions where
  /-- End in milliseconds on the runtime's monotonic clock. -/
  untilMs : Nat
  /-- Milliseconds the request gets from the moment the connection is its own.
  {lit}`untilMs` then only ends the wait for that. {name}`Option.none` uses one clock for
  both. -/
  held : Option Nat := none

/-- Start the clock once, before validation. -/
def budget (opts : RequestOptions) : BaseIO Budget := do
  let ms := if opts.timeout.val < 0 then 0 else opts.timeout.val.toNat
  return { opts with untilMs := (← IO.monoMsNow) + ms }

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
its process group remains owned even when a grandchild holds a pipe. {lit}`partly` gets what the
client printed before a deadline or a cancellation ended it. -/
def run (exe : String) (args : Array String) (verb : String) (b : Budget)
    (effect := false) (stage := Stage.dispatch)
    (partly : Option (IO.Ref ByteArray) := none) : TmuxIO Output := do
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
        if let some seen := partly then seen.set o.stdout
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
