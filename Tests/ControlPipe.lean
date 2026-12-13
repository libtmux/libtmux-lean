module

public import Tests.Check
import Tmux.Control.Transport

/-! Controlled writers make pipe stalls and partial replies reproducible. Each process runs
in a separate group beneath the same Linux supervisor as the native tmux tests. -/

namespace Tests
open Tmux Tmux.Internal

/-- A complete attachment response. The shell's printf needs two percent signs per marker. -/
private def hello := "printf '%%begin 9 1 0\\n%%end 9 1 0\\n'; "

/-- Supply bytes on demand. Always collect the readers even if the test callback fails. -/
private def peer (script : String) (opts : Control.Options) (work : Channel.Shared → TmuxIO α)
    (args : Array String := #[]) : IO (Control.Report α) := do
  let command := #["-c", script, "_"] ++ args
  let run ← TmuxIO.run (Channel.start "/bin/sh" command opts ⟨0⟩)
  let result ← (do
    let _ ← Channel.waitReply run.channel (← budget opts.request)
      { command := "attach-session", stage := .dispatch }
    work run.channel : TmuxIO α).toBaseIO
  Channel.shutdown run result

/-- Wait for a child marker and a known queue size before testing admission or cancellation. -/
private def reached (c : Channel.Shared) (path : System.FilePath) (count : Nat) : TmuxIO Unit := do
  let b ← budget { timeoutMs := 3000 }
  repeat
    b.check "test control queue"
    if (← path.pathExists) && (← c.state.atomically do return (← get).requests) == count then
      return
    IO.sleep 1

/--
The first writer has submitted a mutation. A waiting caller has not. A third call is refused
at the queue bound. Only the first writer should need to reconcile an external effect.
-/
private def cancelled : Suite Unit := do
  let dir ← IO.FS.createTempDir
  try
    let marker := dir / "sent"
    let script := hello ++ "read -r request; printf x >> \"$1\"; exec sleep 12"
    let report ← peer script { maxRequests := 2 } (fun c => do
      let token ← CancelToken.new
      let send := fun name opts => BaseIO.asTask (do
        let f : Failure := { command := name, stage := .dispatch, uncertain := true }
        (Channel.exchange c (← budget opts) f #[name]).toBaseIO) .dedicated
      let first ← send "sent" { cancel := some token }
      reached c marker 1
      let second ← send "waiting" {}
      reached c marker 2
      let last ← send "overflow" {}
      let full := last.get
      token.cancel
      return (first.get, second.get, full)) #[marker.toString]
    let (first, second, full) ← must report.body
    check (full matches .error (.overflow { stage := .prepare, uncertain := false, .. }))
      "queue overflow marked as dispatched"
    check (first matches .error (.cancelled { command := "sent", uncertain := true, .. }))
      "sent request lost uncertainty"
    check (second matches .error .closed) "queued request inherited another writer's cancellation"
    check ((report.terminal matches some (.cancelled _)) && report.exitCode.isSome &&
      report.cleanup.isEmpty) "cancelled writer cleanup"
    check ((← IO.FS.readFile marker) == "x") "cancelled request missing or replayed"
  finally
    IO.FS.removeDirAll dir

/-- Return a partial, excessive or invalid stream during attachment. No callback should run. -/
private def readiness : Suite Unit := do
  for script in ["printf '%%begin 9 1 0\\npartial'", "printf '%%end 9 1 0\\n'",
      "printf '%%begin 9 1 1\\n%%end 9 1 1\\n'", "printf '%%session-changed $2 other\\n'"] do
    let report ← peer script {} fun _ => pure ()
    let failed := match report.body with
      | .error (.protocol _) | .error (.stale _) => true
      | _ => false
    check (failed &&
      report.terminal.isSome && report.exitCode.isSome && report.cleanup.isEmpty)
      "readiness accepted an invalid stream"
  let quiet := fun (_ : Channel.Shared) => pure ()
  let blocked ← peer "exec sleep 12" { request.timeoutMs := 120 } quiet
  check ((blocked.body matches .error (.deadline { uncertain := false, .. })) &&
    blocked.exitCode.isSome && blocked.cleanup.isEmpty) "readiness deadline"
  let logs ← peer "yes diagnostics >&2" { request.stderrLimit := 77 } quiet
  check ((logs.body matches .error (.overflow _)) && logs.stderr.size == 77 &&
    logs.exitCode.isSome && logs.cleanup.isEmpty)
    s!"stderr {logs.terminal.map toString} {logs.stderr.size} {logs.exitCode} {logs.cleanup}"
  -- Redirection on exec closes stdout before the child starts filling stderr.
  let closed ← peer "exec yes diagnostics >&2" { request.stderrLimit := 77 } quiet
  check (!closed.body.isOk && closed.terminal.isSome && closed.stderr.size ≤ 77 &&
    closed.exitCode.isSome && closed.cleanup.isEmpty) "stderr flood after early stdout EOF"
  let queue ← peer "printf '%%pause %%0\\n%%pause %%1\\n'; exec sleep 12" { maxEvents := 1 } quiet
  check ((queue.body matches .error (.overflow _)) && queue.exitCode.isSome)
    "empty payloads exceeded the event count bound"
  let gap ← peer "printf '%%pause %%0\\n'; exec sleep 12" { delivery := .bytes } quiet
  check ((gap.body matches .error (.protocol _)) && gap.exitCode.isSome)
    "ordered bytes crossed a pause"

/-- A blocked input write or missing response can outlive dispatch. Bound both cases. -/
private def dispatch : Suite Unit := do
  let f : Failure := { command := "fixture", stage := .dispatch, uncertain := true }
  let long := String.ofList (List.replicate 16000 'x')
  let stalled ← peer (hello ++ "exec sleep 12") {} fun c => do
    Channel.exchange c (← budget { timeoutMs := 600 }) f #[long]
  check ((stalled.body matches .error (.deadline { uncertain := true, .. })) &&
    stalled.exitCode.isSome && stalled.cleanup.isEmpty) "blocked writer deadline"
  let cut := hello ++ "read -r line; printf '%%begin 9 2 1\\n%%end 9 3 1\\n'"
  let malformed ← peer cut {} fun c => do
    Channel.exchange c (← budget {}) f #["fixture"]
  check ((malformed.body matches .error (.uncertain _ _)) &&
    (malformed.terminal matches some (.protocol _)) && malformed.exitCode.isSome)
    "bad terminator lost uncertainty"
  let started ← IO.monoMsNow
  let held ← peer (hello ++ "read -r line; sleep 12 & exit 0") {} fun _ => pure 42
  check ((held.body matches .ok 42) && held.exitCode == some 0 && !held.cleanup.isEmpty &&
    (held.result matches .error (.cleanup _ _)))
    s!"held pipe {held.exitCode} {held.terminal.map toString} {held.cleanup}"
  check ((← IO.monoMsNow) - started < 4000) "unbounded shutdown"

/-- Exercises attachment, reader, writer and shutdown failures using process witnesses. -/
public def controlPipe : Suite Unit := cancelled *> readiness *> dispatch

end Tests
