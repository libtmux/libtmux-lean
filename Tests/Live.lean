module

public import Tests.Check

/-! Live tests use explicit sockets, with a second connection to test borrowed ownership. -/

open Tmux
namespace Tests

/-- Keep input deterministic by running a known program in the initial pane. -/
private def owned : PrivateOptions := { command := .program "/bin/cat" #["-u"] }

/-- Abort a live scenario at the first failed ownership or identity check. -/
private def expect (condition : Bool) (label : String) : TmuxIO Unit := do
  unless condition do throw (.invalid label)

/-- Open two handles on the same daemon and require each to reject the other's targets. -/
private def verifyBorrow (c : Connection) (s : Snapshot) (target : PaneRef) :
    TmuxIO Connection := do
  withConnection { endpoint := c.endpoint } fun other => do
    expect (other.daemon == c.daemon) "borrow observed different daemon"
    let .error .wrongConnection ← (other.paneRef s target.id).toBaseIO
      | throw (.invalid "foreign observation")
    let .error .wrongConnection ← (other.onePaneRef s.panes).toBaseIO
      | throw (.invalid "foreign pane selection")
    let .error .wrongConnection ← (other.oneWindowRef s.windows).toBaseIO
      | throw (.invalid "foreign window selection")
    let .error .wrongConnection ← (other.oneSessionRef s.sessions).toBaseIO
      | throw (.invalid "foreign session selection")
    let .error .wrongConnection ← (other.oneLinkRef s.windowLinks).toBaseIO
      | throw (.invalid "foreign link selection")
    let .error .wrongConnection ← (other.setPaneTitle target "foreign").toBaseIO
      | throw (.invalid "foreign target")
    let own ← other.snapshot
    let _ ← other.paneRef own target.id
    return other

/-- Validate an owned observation, mutate one target and check cancellation and disappearance. -/
private def inspect (c : Connection) (expected : String) : TmuxIO (Connection × Snapshot) := do
  expect (toString c.daemon.version == expected && toString c.clientVersion == expected)
    "release mismatch"
  TmuxIO.ofIO <| IO.println s!"client {c.clientVersion}, daemon {c.daemon.version}"
  let s ← c.snapshot
  let some times := s.acquisition | throw (.invalid "missing acquisition interval")
  expect (times.startMs ≤ times.endMs && times.daemon == c.daemon) "wrong acquisition interval"
  let target ← c.onePaneRef s.panes
  let _ ← c.oneWindowRef s.windows
  let _ ← c.oneSessionRef s.sessions
  let _ ← c.oneLinkRef s.windowLinks
  let .error (.selection .empty) ← (c.onePaneRef (s.panes.filter (fun _ => false))).toBaseIO
    | throw (.invalid "expected empty pane selection")
  let extra ← c.splitPane target { command := owned.command }
  let two ← c.snapshot
  let .error (.selection (.many 2)) ← (c.onePaneRef two.panes).toBaseIO
    | throw (.invalid "expected multiple pane selection")
  c.killPane extra
  let borrow ← verifyBorrow c s target
  let .error .closed ← borrow.snapshot.toBaseIO | throw (.invalid "borrow still open")
  for value in #["", "α🙂,:'\"\\", "#{pane_id}", "final;", "\\;"] do
    if (expected == "3.7" && value.isEmpty) ||
        (c.daemon.version.atLeast (.stable 7) && value.contains '\\') then
      let launches ← c.clientCount
      let .error (.unsupported ..) ← (c.setPaneTitle target value).toBaseIO
        | throw (.invalid "unrepresentable title accepted")
      expect (launches == (← c.clientCount)) "title refusal after dispatch"
      continue
    c.setPaneTitle target value
    let titles ← c.project Format.paneTitle
    expect (titles == #[value]) s!"title {repr value} read as {repr titles}"
  c.setPaneTitle target "sentinel"
  let .error (.stale _) ← (c.paneRef s ⟨42⟩).toBaseIO | throw (.invalid "unknown ID")
  let cancel ← CancelToken.new
  cancel.cancel
  let .error (.cancelled _) ← (c.setPaneTitle target "cancel" { cancel := some cancel }).toBaseIO
    | throw (.invalid "cancelled write")
  let .error (.deadline _) ← (c.snapshot { timeoutMs := 0 }).toBaseIO
    | throw (.invalid "zero deadline")
  expect ((← c.project Format.paneTitle) == #["sentinel"]) "unexpected side effect"
  let .error (.command failed) ← (c.createSession { name := "main" }).toBaseIO
    | throw (.invalid "duplicate session")
  expect (failed.exitCode.isSome && !failed.stderr.isEmpty) "lost failure information"
  return (c, s)

/-- Test an independently selected executable and the running daemon on its socket. -/
public def live (version : String) : Suite Unit := do
  for name in #["TMUX", "TMUX_PANE", "LIBTMUX_SOCKET", "LIBTMUX_SOCKET_PATH",
      "LIBTMUX_SOCKET_NAME"] do
    check ((← IO.getEnv name).isNone) s!"ambient selector {name}"
  let (c, s) ← TmuxIO.run (withPrivateServer owned (inspect · version))
  check (!(← c.endpoint.path.pathExists)) "owned socket survived"
  rejects c.snapshot (· matches .closed) "escaped connection"
  rejects (c.onePaneRef s.panes) (· matches .closed) "escaped onePaneRef"
  rejects (withConnection { endpoint := c.endpoint } (fun _ => pure ()))
    (· matches .absent) "borrow started a server"
  let addr ← IO.mkRef (none : Option System.FilePath)
  let failed ← withPrivateServerReport (α := Unit) owned fun current => do
    addr.set (some current.endpoint.path)
    throw (.invalid "body")
  check (failed.body matches .error (.invalid "body")) "body failure lost"
  check failed.cleanup.isEmpty "body failure cleanup"
  let some path ← addr.get | throw (IO.userError "skipped body")
  check (!(← path.pathExists)) "failure left socket"
  let setup ← withPrivateServerReport { owned with width := 0 } (fun _ => pure ())
  check ((setup.body matches .error (.invalid _)) && setup.cleanup.isEmpty) "setup failure"
  let signal ← CancelToken.new
  let cancelled ← withPrivateServerReport owned fun owner => do
    signal.cancel
    owner.snapshot { cancel := some signal }
  check ((cancelled.body matches .error (.cancelled _)) && cancelled.cleanup.isEmpty)
    "cancelled body cleanup"

/-- Starting a server is disallowed before the minimum stable release. -/
public def unsupported : Suite Unit := do
  rejects (withPrivateServer owned (fun _ => pure ())) (· matches .unsupportedVersion "3.3")
    "3.3 starter accepted"

/-- Compare a borrowed daemon with a separately selected executable. The wrapper swaps
the socket just before exec. Both the original and the replacement have a pane named %0. -/
public def external (mode path exe release client : String) : Suite Unit := do
  let opts : ConnectOptions := { endpoint := ⟨path⟩, executable := exe }
  if mode == "old" then
    rejects (withConnection opts (fun c => c.createSession { name := "unintended" }))
      (· matches .unsupportedVersion "3.3") "accepted 3.3 daemon under a new executable"
    return
  let result ← TmuxIO.run <| withConnection opts fun c => do
    expect (toString c.clientVersion == client) "wrong borrower executable"
    expect (toString c.daemon.version == release) "daemon version inferred from client"
    if mode == "identity" then
      let some v := Version.parse? release | throw (.invalid "unknown daemon release")
      expect (c.supports .deleteNamed == v.atLeast (.stable 4)) "wrong buffer eligibility"
      expect (c.supports .control == v.atLeast (.stable 7)) "wrong control eligibility"
      expect (c.supports .jsonLayout == v.atLeast (.stable 8)) "wrong layout eligibility"
      return c.daemon.pid
    if mode == "cleanup" then
      let target ← c.paneRef (← c.snapshot) ⟨0⟩
      let report ← c.pasteTextReport target "retained"
      expect report.body.isOk "cleanup replaced paste success"
      let #[note] := report.cleanup | throw (.invalid "expected one cleanup failure")
      expect (note.contains "delete-buffer" && note.contains "exit 23") "lost cleanup stage"
      let .error (.cleanup none #[issue]) := report.result
        | throw (.invalid "missing combined cleanup error")
      expect (issue == note) "cleanup diagnostic changed"
      let _ ← c.waitForText target "retained"
      return c.daemon.pid
    let bytes := (← c.raw #["list-panes", "-F", "#{n:@invalid}:#{@invalid},"]).stdout
    let v := c.daemon.version
    if v.atLeast (.stable 4) && !v.atLeast (.stable 6) then
      expect (!(Protocol.decode #["raw"] bytes).isOk) "accepted transformed raw bytes"
    else
      let frames ← ((Protocol.decode #["raw"] bytes).mapError Error.decode : Except Error _)
      let field := frames[0]?.bind (·[0]?)
      expect (field.map (·.bytes.data) == some #[255, 128]) "lost original bytes"
    expect (!((Format.paneTitle.decode bytes).isOk)) "accepted malformed text"
    if v.atLeast (.stable 7) then
      let escaped := (← c.raw #["list-panes", "-F", "#{q/a:@invalid}"]).stdout
      let encoded ← TmuxIO.ofExcept (Internal.printed escaped)
      let octets ← TmuxIO.ofExcept (Protocol.argument encoded)
      expect (octets.data == #[255, 128]) "lost native octal bytes"
    let graph ← c.snapshot
    let ref ← c.paneRef graph ⟨0⟩
    c.setPaneTitle ref "original-only"
    let .error (.stale _) ← (c.setPaneTitle ref "second-write").toBaseIO
      | throw (.invalid "failed to detect replacement")
    let .error .closed ← c.snapshot.toBaseIO | throw (.invalid "generation still usable")
    return c.daemon.pid
  check (result > 0) "daemon pid"
  IO.println s!"observed pid {result}"

end Tests
