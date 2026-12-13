module

public import Tmux.Error
public import Std.Sync.Mutex

/-! Cancellable client requests with concurrent binary pipe readers. -/

public section
namespace Tmux

/-- A shared cancellation signal. Cancellation never rolls back a tmux command. -/
structure CancelToken where
  /-- Gives each new token a fresh signal shared by every copy. -/
  private mk ::
  /-- Shared across copies of the token so a waiting operation can observe cancellation. -/
  private flag : IO.Ref Bool

/-- Allocate an independent, initially clear signal. -/
def CancelToken.new : BaseIO CancelToken := do return ⟨← IO.mkRef false⟩

/-- Signal cancellation to all operations using this token. -/
def CancelToken.cancel (token : CancelToken) : BaseIO Unit := token.flag.set true

/-- Check the signal without clearing it. -/
def CancelToken.isCancelled (token : CancelToken) : BaseIO Bool := token.flag.get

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
def Budget.locked (b : Budget) (lock : Std.BaseMutex) (verb : String)
    (body : TmuxIO α) : TmuxIO α := do
  repeat
    b.check verb
    if ← lock.tryLock then break
    IO.sleep 1
  try body finally lock.unlock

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
private def drain (handle : IO.FS.Handle) (limit : Nat) (excess : IO.Ref Bool) :
    IO ByteArray := do
  let mut kept := ByteArray.empty
  repeat
    let chunk ← handle.read 16384
    if chunk.isEmpty then break
    let left := limit - kept.size
    if chunk.size > left then excess.set true
    if left > 0 then kept := kept ++ chunk.extract 0 (min left chunk.size)
  return kept

/-- Standard streams for a supervised process client. -/
abbrev Pipes : IO.Process.StdioConfig :=
  { stdin := .null, stdout := .piped, stderr := .piped }

/-- Collect both reader results and the direct child's exit within the cleanup deadline. -/
private def harvest (child : IO.Process.Child Pipes) (out err : Task (Except IO.Error ByteArray))
    (untilMs : Nat) : TmuxIO Output := do
  repeat
    if (← IO.hasFinished out) && (← IO.hasFinished err) then
      if let some status ← TmuxIO.ofIO child.tryWait then
        return ⟨status, ← TmuxIO.ofIO (IO.ofExcept out.get), ← TmuxIO.ofIO (IO.ofExcept err.get)⟩
    if (← IO.monoMsNow) ≥ untilMs then
      throw (.cleanup none #["client group did not finish before cleanup deadline"])
    IO.sleep 1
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
  let out ← IO.asTask (drain child.stdout b.stdoutLimit excess) .dedicated
  let err ← IO.asTask (drain child.stderr b.stderrLimit excess) .dedicated
  let f : Failure := { command := verb, stage, uncertain := effect }
  repeat
    let stop ← b.interruption f
    if stop.isSome || (← excess.get) then
      -- No wait or tryWait has consumed the PID. Include pipe holders in the stop.
      let cause := stop.getD (.overflow f)
      let killed ← child.kill.toBaseIO
      let result ← (harvest child out err ((← IO.monoMsNow) + 1500)).toBaseIO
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
    if (← IO.hasFinished out) && (← IO.hasFinished err) then
      if let some status ← TmuxIO.ofIO child.tryWait then
        if ← excess.get then
          let diagnostic := err.get.toOption.getD ByteArray.empty
          throw (.overflow { f with exitCode := some status, stderr := diagnostic })
        match out.get, err.get with
        | .ok stdout, .ok stderr => return ⟨status, stdout, stderr⟩
        | _, _ => throw (.uncertain { f with exitCode := some status } "pipe read failed")
    IO.sleep 1
  throw (.protocol "client did not return")

end Internal
end Tmux
