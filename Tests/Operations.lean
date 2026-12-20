module

public import Tests.Scenario

/-! Test public operations independently of the command renderers. -/

open Tmux
namespace Tests

/-- Test native percentage sizing, literal input, explicit keys and joined screen text. -/
private def input (c : Connection) : Scenario Unit := do
  let p ← initialPane c
  let right ← c.splitPane p {
    placement := .right, size := .percent (Percent.ofNat 40), command := cat }
  let rows := (← c.snapshot).panes.filter (·.id == right.id)
  verify (rows.first?.map (·.width) == some 72) "40% of 180"
  c.sendText right "-status;"
  let line ← c.waitForText right "-status;"
  verify (line.startsWith "-status;\n") "literal option and separator"
  c.sendKeys right #[.enter]
  let echoed ← c.waitForText right "-status;\n-status;"
  verify (echoed.startsWith "-status;\n-status;\n") "only explicit Enter reaches cat"
  let long := String.ofList (List.replicate 80 'x') ++ "joined"
  c.sendText right long
  let joined ← c.waitForText right long
  verify (joined.contains long) "join wrapped lines"
  verify (!(← c.captureText right).contains long) "plain screen has a soft line break"
  let seen ← c.captureBytes right { joinWrapped := true }
  verify (seen == joined.toUTF8) "byte capture retained line endings"
  if c.supports .trimCapture then
    c.sendText p "x"
    let _ ← c.waitForText p "x"
    let padded ← c.captureBytes p { keepSpaces := true }
    let trimmed ← c.captureBytes p { keepSpaces := true, trimUnused := true }
    verify (trimmed.size < padded.size) s!"trimmed grid {trimmed.size}/{padded.size}"
  else
    refused c (c.captureBytes right { trimUnused := true }) (.capability .trimCapture)
  if c.supports .lineFlags then
    let flags ← c.captureText right { lineFlags := true }
    verify (flags.startsWith "- -status;") s!"missing row flags {repr (flags.take 18).toString}"
    let keys ← c.listKeys "prefix"
    verify (keys.contains "c" && keys.contains "d") "formatted key bindings"
    let paths ← c.processFields .path
    verify (paths.size == 2 && paths.all (fun (_, v) => v.startsWith "/")) "q/a process paths"
  else
    refused c (c.captureText right { lineFlags := true }) (.capability .lineFlags)
    refused c (c.listKeys "prefix") (.capability .keyFormat)
    refused c (c.processFields .command) (.native .argumentEscapingFormat)
  let v := c.daemon.version
  if v.atLeast (.stable 4) && !v.atLeast (.stable 6) then
    refused c (c.processField right .path) (.native .bytePreservingProcessField)
  else
    verify ((← c.processField right .path).startsWith "/") "process path witness"
  if v.atLeast (.stable 5) then
    verify ((← c.runJob "printf 'hi'") == "hi\n".toUTF8) "job output"
  else
    refused c (c.runJob "printf 'hi'") (.defect .jobOutput)

/-- Make hooks print the only match and require polling to reject untrustworthy observations. -/
private def untargeted (c : Connection) : Scenario Unit := do
  let p ← initialPane c
  for scope in [#["-g"], #["-t", "$0"]] do
    let hook := "after-capture-pane[21]"
    let _ ← c.raw (#["set-hook"] ++ scope ++ #[hook, "display-message -p HOOK-ONLY"])
    let raw ← c.raw #["capturep", "-pJ", "-t", p.id.render]
    verify ((String.fromUTF8? raw.stdout).any (·.contains "HOOK-ONLY")) "hook did not fire"
    let result ← (c.waitForText p "HOOK-ONLY" { timeoutMs := 800 }).toBaseIO
    verify (result matches .error (.protocol _)) "hook-only match"
    let _ ← c.raw (#["set-hook", "-u"] ++ scope ++ #[hook])
    let suffix := #["after-display-message", "display-message -p suffix"]
    let _ ← c.raw (#["set-hook"] ++ scope ++ suffix)
    verify ((← (c.processField p .path).toBaseIO) matches
      .error (.protocol _) | .error (.unsupported ..)) "process path with owner suffix"
    let _ ← c.raw (#["set-hook", "-u"] ++ scope ++ #["after-display-message"])
  let _ ← c.raw #["set-hook", "-g", "client-attached", "set-option -g @attached yes"]
  let never ← (c.waitForText p "absent" { timeoutMs := 200 }).toBaseIO
  verify (never matches .error (.deadline _)) "wait deadline after sparse hook removal"
  verify (← c.raw #["show-options", "-gqv", "@attached"]).stdout.isEmpty "polling attached"
  let _ ← c.raw #["set-option", "-gw", "remain-on-exit", "on"]
  let second ← c.splitPane p { command := .shell "printf DEAD; exit 0" }
  let limit := (← IO.monoMsNow) + 3000
  repeat
    if ((← c.snapshot).findPane? second.id).any (·.dead) then break
    if (← IO.monoMsNow) > limit then throw (Error.invalid "pane never exited")
  let dead ← (c.waitForText second "DEAD").toBaseIO
  verify (dead matches .error (.stale _)) "retained dead pane satisfied wait"

/-- Verify {name}`Connection.hasSession` requires an exact session name match. -/
private def exactSession (c : Connection) : Scenario Unit := do
  let created ← c.createSession { name := "workbench", directory := some "/tmp", command := cat }
  verify (← c.hasSession "workbench") "existing exact session"
  verify (!(← c.hasSession "work")) "prefix matched a longer session name"
  verify (!(← c.hasSession created.session.id.render)) "session ID matched as a session name"
  verify (!(← c.hasSession "workbench:0")) "colon target suffix matched session"
  verify (!(← c.hasSession "workbench.0")) "dot target suffix matched session"
  -- Verify -c directory and immediate pane handle usability without an extra snapshot.
  c.sendText created.pane "ok"
  discard <| c.waitForText created.pane "ok"
  let pwdPane ← c.splitPane created.pane {
    directory := some "/tmp", command := .shell "pwd; sleep 5" }
  discard <| c.waitForText pwdPane "/tmp"
  c.killPane pwdPane
  let popRes ← (c.displayPopup { title := some "test", command := .shell "true" }).toBaseIO
  verify (popRes matches .error (.command _)) "displayPopup without client should fail cleanly"
  c.killSession created.session

/-- Live command tests including visible text and excluded output. -/
public def operations : Suite Unit := do
  scenario input
  scenario untargeted
  scenario exactSession

end Tests
