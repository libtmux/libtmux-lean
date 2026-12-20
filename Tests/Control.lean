module

public import Tests.Scenario
import Tmux.Control
import Tests.ControlStreams

/-! A foreground daemon has a fresh control attachment for each case. The native client list,
pane contents and hook program supply witnesses independent of the control parser. -/

namespace Tests
open Tmux

/-- Ensures a live attachment really disappeared before another case starts. -/
private def noClients (c : Connection) : Scenario Unit := do
  let clients ← c.project Tmux.Format.clients
  verify clients.isEmpty "control client survived scope"

/-- The first session in each fresh fixture is the only valid source of output. -/
private def firstSession (c : Connection) : TmuxIO SessionRef := do
  c.oneSessionRef (← c.snapshot).sessions

/-- Preserves assertion counts only after confirming independent exit and cleanup evidence. -/
private def attached (c : Connection) (session : SessionRef) (opts : Control.Options)
    (work : Control opts.delivery → Scenario Unit) (status : UInt32 := 0) : Scenario Unit := do
  let report ← c.withControlReport session opts fun client => (work client).run 0
  let (_, n) ← report.result
  verify (report.exitCode == some status && report.stderr.isEmpty &&
    report.terminal.isNone && report.cleanup.isEmpty) s!"control exit {report.exitCode}"
  modify (· + n)
  noClients c

/-- Matches selected notifications within one receive deadline, skipping unrelated owner events. -/
private def untilEvent (client : Control) (accept : Control.Event → Bool) : TmuxIO Unit := do
  let deadline := (← IO.monoMsNow) + 4000
  repeat
    let left := Std.Time.Millisecond.Offset.ofNat (deadline - (← IO.monoMsNow))
    let event ← client.nextEvent { timeout := left }
    if accept event then return

/-- Covers the no-attachment floor, foreign handles, explicit reconnection and escaped clients. -/
private def boundaries (c : Connection) : Scenario Unit := do
  let session ← firstSession c
  if !c.supports .control then
    for mode in [Control.Delivery.events, .snapshots, .bytes] do
      refused c (c.withControl session { delivery := mode } fun _ => pure ()) (.capability .control)
    noClients c
    return
  if !c.supports .jsonLayout then
    refused c (c.withControl session { newLayouts := true } fun _ => pure ())
      (.capability .jsonLayout)
  let invalid ← c.withControlReport session { maxEvents := 0 } fun _ => pure ()
  verify ((invalid.body matches .error (.invalid _)) && invalid.exitCode.isNone)
    "invalid queue limit reached attach"
  let before ← c.clientCount
  let first ← c.withControl session {} fun client => pure client
  verify ((← c.clientCount) == before + 1) "one attachment"
  verify ((← first.listPanes.toBaseIO) matches .error .closed) "escaped command"
  verify ((← first.nextEvent.toBaseIO) matches .error .closed) "escaped event reader"
  noClients c
  attached c session {} fun client => do
    let graph ← c.snapshot
    let row ← graph.attachedClients.one
    verify (row.name == client.clientName && row.name == s!"client-{row.pid}" &&
      row.sessionId == some session.id) "control client identity"
    verify ((← first.listSessions.toBaseIO) matches .error .closed) "reconnect revived old handle"
    let other ← withConnection { endpoint := c.endpoint } fun borrower => initialPane borrower
    verify ((← (client.sendText other "wrong").toBaseIO) matches .error .wrongConnection)
      "foreign control target"
    let cs ← client.listSessions
    verify (cs.guard.fromClient && cs.value == #[session.id]) "new client listing"

/-- Concurrent callers must each receive the right shape and a different complete guard. -/
private def concurrent (client : Control) : Scenario Unit := do
  let mut requests := #[]
  for i in [:9] do
    let work : TmuxIO (Control.Guard × Bool) := do
      match i % 3 with
      | 0 =>
        let r ← client.listSessions
        return (r.guard, r.value == #[⟨0⟩])
      | 1 =>
        let r ← client.listWindows
        return (r.guard, r.value == #[⟨0⟩])
      | _ =>
        let r ← client.listPanes
        return (r.guard, r.value == #[(⟨0⟩, 180)])
    requests := requests.push (← BaseIO.asTask work.toBaseIO .dedicated)
  let mut seen := #[]
  for pending in requests do
    let (g, ok) ← pending.get
    verify (ok && g.fromClient && !seen.contains g.number) "crossed control replies"
    seen := seen.push g.number

/-- A generated block precedes the first listing. A guarded error precedes a successful one. -/
private def replies (c : Connection) : Scenario Unit := do
  let session ← firstSession c
  let p ← initialPane c
  let gone ← c.splitPane p { command := cat }
  c.killPane gone
  let _ ← c.raw #["set-hook", "-g", "after-display-message", "display-message -p generated"]
  let run := fun (client : Control) => (show Scenario Unit from do
    concurrent client
    untilEvent client fun
      | .generated block => !block.guard.fromClient && block.body == "generated\n".toUTF8
      | _ => false
    let _ ← c.raw #["set-hook", "-gu", "after-display-message"]
    let v := c.daemon.version
    let title := if v.atLeast (.stable 4) && !v.atLeast (.stable 6) then
        "界 'quote' $$ \"lit\" #{pane_id};"
      else
        "界 'quote' $x \"lit\" #{pane_id};"
    let set ← client.setPaneTitle p title
    verify (set.guard.fromClient && (← c.project Tmux.Format.paneTitle) == #[title])
      "literal control arguments"
    let token ← CancelToken.new
    token.cancel
    let aborted ← (client.setPaneTitle p "cancelled" { cancel := some token }).toBaseIO
    verify (aborted matches .error (.cancelled { uncertain := false, .. })) "pre-write cancel"
    verify ((← c.project Tmux.Format.paneTitle) == #[title]) "cancelled mutation applied"
    let bad ← (client.sendText gone "never").toBaseIO
    verify (match bad with
      | .error (.command result) => !result.stderr.isEmpty && !result.uncertain
      | _ => false) "guarded rejection"
    let good ← client.listPanes
    verify (good.guard.number > set.guard.number && good.value == #[(p.id, 180)])
      "error consumed later listing")
  attached c session {} run 1

/-- Waits for the exact bytes echoed by both the terminal and cat, regardless of chunking. -/
private def echoed (client : Control) (id : PaneId) (line : String) : Scenario Unit := do
  let expected := (line ++ "\r\n" ++ line ++ "\r\n").toUTF8
  let mut actual := ByteArray.empty
  let deadline := (← IO.monoMsNow) + 4000
  while actual.size < expected.size do
    let left := Std.Time.Millisecond.Offset.ofNat (deadline - (← IO.monoMsNow))
    let item ← client.nextEvent { timeout := left }
    if let .output data := item then
      verify (data.pane == id) "wrong pane for echoed bytes"
      actual := actual ++ data.bytes
  verify (actual == expected) s!"unexpected output {repr actual.data}"

/-- Already queued bytes survive off. The independent capture proves suppressed text was printed. -/
private def suppression (c : Connection) : Scenario Unit := do
  let session ← firstSession c
  let p ← initialPane c
  attached c session {} fun client => do
    let _ ← client.sendText p "before;"
    let _ ← client.sendKeys p #[.enter]
    let _ ← c.waitForText p "before;\nbefore;"
    let _ ← client.setOutput p .off
    echoed client p.id "before;"
    -- With all clients off, tmux can suspend reads from the pane itself.
    c.withControl session {} fun observer => do
      c.sendText p "absent"
      c.sendKeys p #[.enter]
      let _ ← c.waitForText p "absent\nabsent"
      discard <| (echoed observer p.id "absent").run 0
    let _ ← client.setOutput p .on
    let _ ← client.sendText p "after"
    let _ ← client.sendKeys p #[.enter]
    echoed client p.id "after"
    let _ ← client.setOutput p .pause
    untilEvent client fun event => event matches .paused ⟨0⟩
    let _ ← client.setOutput p .resume
    untilEvent client fun event => event matches .continued ⟨0⟩
    verify ((← client.listSessions).value == #[session.id]) "pause crossed a reply"

/-- Control layout negotiation stays local to an attachment. -/
private def negotiated (c : Connection) : Scenario Unit := do
  let session ← firstSession c
  let graph ← c.snapshot
  let w ← c.windowRef graph ⟨0⟩
  let p ← c.paneRef graph ⟨0⟩
  let hasFloat := c.daemon.version.atLeast (.stable 7)
  let modern := c.supports .jsonLayout
  let floatPane ← if hasFloat then some <$> c.newFloatingPane p cat modern else pure none
  attached c session {} fun client => do
    let old := (← client.windowLayout w).value
    verify (old.encoding == .legacy) "unnegotiated layout"
    verify (old.placement? p.id matches some (.tiled _)) "lost tiled geometry"
    if let some f := floatPane then
      if !modern then verify (old.floating.map (·.pane.id) == #[f.id]) "old floating layout"
  if let some f := floatPane then
    if modern then
      attached c session { newLayouts := true } fun client => do
        let current := (← client.windowLayout w).value
        verify (current.encoding == .json && current.floating.map (·.pane.id) == #[f.id])
          "negotiated JSON layout"
        verify (← c.isModal f) "modal flag lost across control attachment"
    c.killPane f

/-- Verifies 0-subprocess {name}`Control.snapshot` and typed control command parity. -/
private def parityAndSnapshot (c : Connection) : Scenario Unit := do
  let session ← firstSession c
  attached c session {} fun client => do
    let before ← c.clientCount
    let snap ← client.snapshot
    verify ((← c.clientCount) == before) "control snapshot launched a subprocess"
    verify (snap.sessions.size == 1 && snap.panes.size == 1 &&
      snap.attachedClients.size == 1) "unexpected control snapshot counts"
    let s2 ← client.createSession { name := "ctrl-s2", command := cat }
    verify s2.guard.fromClient "createSession guard"
    verify (← client.hasSession "ctrl-s2").value "control hasSession exact"
    verify (!(← client.hasSession "ctrl-s").value) "control hasSession prefix rejected"
    verify (!(← client.hasSession s2.value.session.id.render).value)
      "control hasSession session ID rejected"
    let .error (.invalid _) ← (client.displayPopup { title := some "pop" }).toBaseIO
      | throw (.invalid "Control.displayPopup bypassed CLIENT_CONTROL refusal")
    let rRenS ← client.renameSession s2.value.session "ctrl-s2-ren"
    verify (rRenS.guard.number > s2.guard.number) "renameSession guard order"
    let w2 ← client.newWindow s2.value.session { name := "ctrl-w2", command := cat }
    let rRenW ← client.renameWindow w2.value.window "ctrl-w2-ren"
    let rSelW ← client.selectWindow w2.value.window
    verify (rRenW.guard.number > w2.guard.number && rSelW.guard.number > rRenW.guard.number)
      "window parity guard order"
    let p2 := w2.value.pane
    let p3 ← client.splitPane p2 { command := cat }
    let _ ← client.selectPane p3.value
    let _ ← client.resizePane p3.value .up (.ofNat 2)
    let _ ← client.swapPane p2 p3.value
    let _ ← client.clearHistory p3.value
    let _ ← client.selectLayout w2.value.window .evenVertical
    let saved ← client.windowLayout w2.value.window
    let _ ← client.selectLayout w2.value.window .evenHorizontal
    let _ ← client.applyLayout w2.value.window saved.value
    verify ((← client.windowLayout w2.value.window).value.source == saved.value.source)
      "control applyLayout mismatch"
    let titles ← client.project Format.paneTitle
    verify (titles.value.size ≥ 2) "control project parity"
    let titleCmd ← TmuxIO.ofExcept (Command.setPaneTitle p3.value.id "ctrl-cmd")
    let _ ← client.run titleCmd
    let ctrlOpt : OptionKey String := .user "ctrl_opt"
    let _ ← client.setOption (.pane p3.value) ctrlOpt "ok"
    verify ((← client.getOption (.pane p3.value) ctrlOpt).value == some "ok")
      "control getOption parity"
    let _ ← client.unsetOption (.pane p3.value) ctrlOpt
    let _ ← client.setOption (.pane p3.value) .mouse true
    verify ((← client.getOption (.pane p3.value) .mouse).value == some true)
      "control typed bool option parity"
    let _ ← client.unsetOption (.pane p3.value) .mouse
    let _ ← client.setBuffer "ctrlbuf" "hello"
    let _ ← client.pasteBuffer p3.value "ctrlbuf"
    let _ ← client.waitForText p3.value "hello"
    verify ((← client.captureText p3.value).value.contains "hello") "control captureText parity"
    if c.supports .deleteNamed then
      let _ ← client.deleteBuffer "ctrlbuf"
    let _ ← client.setHook (.session s2.value.session) .afterSelectPane ""
    verify ((← client.getHooks (.session s2.value.session) .afterSelectPane).value.isSome)
      "control getHooks parity"
    let _ ← client.unsetHook (.session s2.value.session) .afterSelectPane
    let _ ← client.raw #["list-sessions", "-F", "#{session_id}"]
    let .error (.invalid _) ← (client.raw #["refresh-client", "-t", client.clientName]).toBaseIO
      | throw (.invalid "Control.raw bypassed refresh-client refusal")
    let _ ← client.rawUnchecked #["list-commands", "has-session"]
    let plan : Plan := ⟨p3.value, #[.title "planned"]⟩
    let report ← client.runPlan plan
    verify report.failure?.isNone "control runPlan parity"
    let generic : TmuxIO (Control.Receipt String) :=
      TmuxClient.captureText client p3.value
    verify ((← generic).value.contains "hello") "TmuxClient generic control"
    let _ ← client.killPane p3.value
    let _ ← client.killWindow w2.value.window
    let _ ← client.killSession s2.value.session
    let afterSnap ← client.snapshot
    verify ((← c.clientCount) == before) "control parity ops launched subprocesses"
    verify (afterSnap.sessions.size == 1) "control parity teardown left extra session"

/-- Exercises the supported and unsupported sides of the attachment boundary. -/
public def control : Suite Unit := scenario fun c => do
  boundaries c
  if c.supports .control then
    replies c
    if c.supports .controlPaneOff then
      suppression c
    else
      let p ← initialPane c
      attached c (← firstSession c) {} fun client => do
        refused c (client.setOutput p .off) (.capability .controlPaneOff)
    negotiated c
    parityAndSnapshot c
    controlStreams c (← firstSession c)
    noClients c
  else verify (!(c.supports .controlPaneOff)) "pre-control off"

end Tests
