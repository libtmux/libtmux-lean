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
  let beforeSnap ← c.clientCount
  let s ← c.snapshot
  expect ((← c.clientCount) == beforeSnap + 1) "snapshot launched more than one client"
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
  let beforeTitle ← c.clientCount
  c.setPaneTitle target "sentinel"
  expect ((← c.clientCount) == beforeTitle + 1) "setPaneTitle launched more than one client"
  let .error (.stale _) ← (c.paneRef s ⟨42⟩).toBaseIO | throw (.invalid "unknown ID")
  let cancel ← CancelToken.new
  cancel.cancel
  let .error (.cancelled _) ← (c.setPaneTitle target "cancel" { cancel := some cancel }).toBaseIO
    | throw (.invalid "cancelled write")
  let .error (.deadline _) ← (c.snapshot { timeout := 0 }).toBaseIO
    | throw (.invalid "zero deadline")
  expect ((← c.project Format.paneTitle) == #["sentinel"]) "unexpected side effect"
  let .error (.command failed) ← (c.createSession { name := "main" }).toBaseIO
    | throw (.invalid "duplicate session")
  expect (failed.exitCode.isSome && !failed.stderr.isEmpty) "lost failure information"
  let launches ← c.clientCount
  let .error (.invalid _) ← (c.raw #["list-commands"]).toBaseIO
    | throw (.invalid "reviewed raw accepted unreviewed command")
  for bad in [#[], #[""], #["list-commands", "a\x00b"], #["-V"],
      #["-S", "/tmp/other", "list-commands"]] do
    let .error (.invalid _) ← (c.rawUnchecked bad).toBaseIO
      | throw (.invalid "rawUnchecked accepted invalid argv")
  expect (launches == (← c.clientCount)) "pre-dispatch raw refusal launched client"
  let cmdsOut ← c.rawUnchecked #["list-commands", "has-session"]
  expect ((String.fromUTF8? cmdsOut.stdout).any (·.contains "has-session"))
    "list-commands missing has-session"
  let .error (.overflow over) ←
      (c.rawUnchecked #["list-commands"] { stdoutLimit := 1 }).toBaseIO
    | throw (.invalid "unchecked raw exceeded stdout limit")
  expect over.uncertain "unchecked raw overflow lost effect uncertainty"
  let .error (.cancelled _) ←
      (c.rawUnchecked #["list-commands"] { cancel := some cancel }).toBaseIO
    | throw (.invalid "cancelled rawUnchecked")
  let .error (.deadline _) ←
      (c.rawUnchecked #["list-commands"] { timeout := 0 }).toBaseIO
    | throw (.invalid "zero-deadline rawUnchecked")
  -- Exercise new W2 typed operations, open schemas, waitFor and multi-entity queries.
  expect (← c.hasSession "main") "hasSession missed main"
  expect (!(← c.hasSession "missing-w2-session")) "hasSession matched missing session"
  c.setEnvironment "W2_ENV" "val=1"
  let envs ← c.showEnvironment
  expect (envs.contains ("W2_ENV", some "val=1")) "showEnvironment missing W2_ENV"
  c.unsetEnvironment "W2_ENV"
  c.setOption (.session (← c.oneSessionRef s.sessions)) (.user "w2tag") "hello"
  let tagSchema := Prod.mk <$> Format.panePid <*> Format.stringField (.ofString "@w2tag")
  let projected ← c.project tagSchema
  expect (projected.size == 1 && projected[0]?.any (fun (pid, v) => pid > 0 && v == "hello"))
    "custom Format field or panePid mismatch"
  let sessionRows ← (Query.sessions (SessionPred.nameEq "main")).fetch c
  expect (sessionRows.size == 1) "Query.sessions mismatch"
  let windowRows ← (Query.windows (WindowPred.natAtLeast .width 10)).fetch c
  expect (windowRows.size == 1) "Query.windows mismatch"
  let winRef ← c.oneWindowRef windowRows
  c.clearHistory target
  let paired ← c.splitPane target { command := owned.command }
  c.resizePane paired .left (.ofNat 4)
  c.swapPane target paired
  c.rotateWindow winRef
  c.selectWindow winRef
  c.pipePane target none
  c.sendKeys target #[Key.named "Space", ← TmuxIO.ofExcept (Key.withCtrl .left)]
  c.bindKey "w2-test-table" .f5 #["display-message", "ok"] false (some "w2 test note")
  c.unbindKey "w2-test-table" .f5
  c.setHook .global (.named "after-display-message") "display-message -p ok"
  let beforeHookSnap ← c.clientCount
  let hookedSnap ← c.snapshot
  expect (hookedSnap.sessions.size == 1) "snapshot fallback under after-display-message hook"
  expect ((← c.clientCount) == beforeHookSnap + 5)
    "snapshot fallback did not run compound attempt plus four separate listings"
  let hooks ← c.getHooks .global (.named "after-display-message")
  expect (hooks.any fun hs => hs.size == 1) "hook round trip missing entry"
  c.unsetHook .global (.named "after-display-message")
  c.killPane paired
  let seen ← c.waitFor (fun conn => do
    let snaps ← conn.project Format.paneTitle
    return if snaps.contains "sentinel" then some true else none) { timeout := 2000 }
  expect seen "waitFor returned false"
  let .error (.deadline _) ←
      (c.waitFor (fun _ => pure (none : Option Bool)) { timeout := 0 }).toBaseIO
    | throw (.invalid "waitFor missed zero deadline")
  c.setBuffer "w2save" "saved-payload"
  let tmpDir ← TmuxIO.ofIO (IO.FS.createTempDir)
  try
    let bufFile := (tmpDir / "w2buf.txt").toString
    c.saveBuffer bufFile (some "w2save")
    c.loadBuffer bufFile (some "w2loaded")
    let reloaded ← c.raw #["show-buffer", "-b", "w2loaded"]
    expect (reloaded.stdout == "saved-payload".toUTF8) "loadBuffer/saveBuffer mismatch"
    let aliasPath := tmpDir / "alias.sock"
    TmuxIO.ofIO (IO.FS.hardLink c.endpoint.path aliasPath)
    let beforeAlias ← c.clientCount
    let _ ← c.project Format.paneTitle
    expect ((← c.clientCount) == beforeAlias + 1) "hard-linked socket alias forced extra probe"
    let uidOut ← TmuxIO.ofIO (IO.Process.output { cmd := "id", args := #["-u"] })
    let isRoot := uidOut.stdout.trimAscii.toString == "0"
    let chmodDir := fun (mode : String) (dir : System.FilePath) => do
      let out ← TmuxIO.ofIO (IO.Process.output { cmd := "chmod", args := #[mode, dir.toString] })
      expect (out.exitCode == 0) s!"chmod {mode} failed"
    let roDir := tmpDir / "ro"
    TmuxIO.ofIO (IO.FS.createDir roDir)
    let roSock := roDir / "s"
    TmuxIO.ofIO (IO.FS.hardLink c.endpoint.path roSock)
    chmodDir "0555" roDir
    try
      let roTitles ← withConnection { endpoint := ⟨roSock⟩ } fun borrowed =>
        borrowed.project Format.paneTitle
      expect (roTitles == #["sentinel"]) "read-only sibling fallback failed"
    finally
      discard (chmodDir "0700" roDir).toBaseIO
    if let some sockParent := c.endpoint.path.parent then
      let entries ← TmuxIO.ofIO sockParent.readDir
      expect (!(entries.any (·.fileName.startsWith ".lt-"))) "sibling pin dir leaked"
    if ← TmuxIO.ofIO (System.FilePath.mk "/dev/shm").pathExists then
      let shmDir := System.FilePath.mk (s!"/dev/shm/lt-exdev-{c.daemon.pid}")
      if (← (TmuxIO.ofIO (IO.FS.createDir shmDir)).toBaseIO).isOk then
        try
          let shmProbe := shmDir / "probe"
          TmuxIO.ofIO (IO.FS.writeFile shmProbe "x")
          let exdev ← (TmuxIO.ofIO (IO.FS.hardLink shmProbe (tmpDir / "exdev"))).toBaseIO
          if !exdev.isOk then
            let shmSock := shmDir / "s"
            let daemon ← TmuxIO.ofIO (IO.Process.spawn {
              cmd := "tmux", stdin := .null, stdout := .null, stderr := .null
              setsid := true, env := Internal.isolatedEnv
              args := #["-D", "-S", shmSock.toString, "-u", "-f", "/dev/null"] })
            try
              let untilMs := (← IO.monoMsNow) + 2000
              let mut ready := false
              while !ready && (← IO.monoMsNow) < untilMs do
                match ← (withConnection { endpoint := ⟨shmSock⟩ } fun _ => pure ()).toBaseIO with
                | .ok () => ready := true
                | .error .absent | .error (.identity _) => Internal.pause untilMs 2
                | .error e => throw e
              expect ready "shm daemon did not listen in time"
              let sibTitles ← withConnection { endpoint := ⟨shmSock⟩ } fun borrowed => do
                let shmEntries ← TmuxIO.ofIO shmDir.readDir
                let some sib := shmEntries.find? (·.fileName.startsWith ".lt-")
                  | throw (.invalid "missing shm sibling pin dir")
                let statArgs := if System.Platform.isOSX
                  then #["-f", "%Lp", sib.path.toString] else #["-c", "%a", sib.path.toString]
                let statOut ← TmuxIO.ofIO (IO.Process.output { cmd := "stat", args := statArgs })
                expect (statOut.exitCode == 0 && statOut.stdout.trimAscii.toString == "700")
                  "sibling pin dir is not mode 0700"
                let _ ← borrowed.createSession
                  { name := "shm", command := .program "/bin/cat" #["-u"] }
                borrowed.project Format.paneTitle
              expect (!sibTitles.isEmpty) "shm sibling pin failed"
              let sibEntries ← TmuxIO.ofIO shmDir.readDir
              expect (!(sibEntries.any (·.fileName.startsWith ".lt-"))) "shm sibling leaked"
              if !isRoot then
                chmodDir "0555" shmDir
                try
                  let refused ←
                    (withConnection { endpoint := ⟨shmSock⟩ } fun _ => pure ()).toBaseIO
                  expect (refused matches .error (.identity _))
                    "EXDEV accepted under PinPolicy.require"
                  let directTitles ← withConnection {
                      endpoint := ⟨shmSock⟩, pinPolicy := .fallbackDirect
                    } fun borrowed => borrowed.project Format.paneTitle
                  expect (!directTitles.isEmpty) "PinPolicy.fallbackDirect failed on EXDEV"
                finally
                  discard (chmodDir "0700" shmDir).toBaseIO
            finally
              let _ ← (TmuxIO.ofIO (IO.Process.output {
                cmd := "kill", args := #["-TERM", toString daemon.pid] })).toBaseIO
              let endMs := (← IO.monoMsNow) + 1000
              let mut reaped := false
              while !reaped && (← IO.monoMsNow) < endMs do
                if (← TmuxIO.ofIO daemon.tryWait).isSome then reaped := true
                else Internal.pause endMs 2
              if !reaped then
                let _ ← (TmuxIO.ofIO daemon.kill).toBaseIO
                let _ ← (TmuxIO.ofIO daemon.wait).toBaseIO
        finally
          let _ ← (TmuxIO.ofIO (IO.FS.removeDirAll shmDir)).toBaseIO
  finally
    let _ ← (TmuxIO.ofIO (IO.FS.removeDirAll tmpDir)).toBaseIO
  let planReport ← ({
    start := target
    steps := #[.clearHistory, .title "sentinel"]
  } : Plan).run c
  expect (planReport.failure?.isNone) "W2 Plan.run clearHistory failed"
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
  rejects (c.rawUnchecked #["list-commands"]) (· matches .closed)
    "escaped rawUnchecked"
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
      expect (c.supports .control) "wrong control eligibility"
      expect (c.supports .controlPaneOff == v.atLeast (.stable 7))
        "wrong control pane off eligibility"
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
