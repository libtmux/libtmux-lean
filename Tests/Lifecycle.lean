module

public import Tests.Scenario

/-! Native topology and per-target failure behavior on a fresh, known graph. -/

open Tmux
namespace Tests

/-- Resolve a single observed placement, preserving its session and expected window. -/
private def slot (c : Connection) (session : SessionId) (index : Nat) : TmuxIO LinkRef := do
  let graph ← c.snapshot
  c.oneLinkRef ((graph.windowLinksIn session).filter (·.index == index))

/-- Check the reported identity as well as the error category. The other target is still usable. -/
private def stale (label expected : String) (action : TmuxIO Unit) : Scenario Unit := do
  let .error (.stale actual) ← action.toBaseIO | throw (.invalid s!"{label} did not report stale")
  verify (actual == expected) s!"{label} blamed {actual} instead of {expected}"

/-- Remove one session, then try both directions of each operation across the lost boundary. -/
private def destinations (c : Connection) : Scenario Unit := do
  let old ← c.snapshot
  let owner ← c.sessionRef old ⟨0⟩
  let w ← c.windowRef old ⟨0⟩
  let p ← c.paneRef old ⟨0⟩
  let a ← slot c owner.id 0
  let peer ← c.createSession { name := "peer", command := cat }
  let target := peer.window
  let q := peer.pane
  let b ← slot c peer.session.id 0
  c.killSession peer.session
  let before ← c.clientCount
  stale "move-pane destination" q.id.render (c.movePane p q .right)
  stale "move-pane source" q.id.render (c.movePane q p .left)
  stale "link-window destination" peer.session.id.render (c.linkWindow w peer.session 11)
  stale "link-window source" target.id.render (c.linkWindow target owner 12)
  stale "move-window destination" peer.session.id.render (c.moveWindow a peer.session 13)
  stale "move-window source" s!"{peer.session.id}:0" (c.moveWindow b owner 14)
  verify ((← c.clientCount) == before + 6) "a failed lookup launched another command"
  let after ← c.snapshot
  verify (after.panes.toArray == old.panes.toArray &&
    after.windowLinks.toArray == old.windowLinks.toArray) "a surviving target changed"

/-- The four FORMAT-aware name arguments take literal data. Break-pane already reads a literal. -/
private def literalNames (c : Connection) : Scenario Unit := do
  let initial ← c.snapshot
  let main ← c.sessionRef initial ⟨0⟩
  let w ← c.windowRef initial ⟨0⟩
  let p ← c.paneRef initial ⟨0⟩
  let first := "tasks #S #{pane_id} ##"
  let other := "界#S-##{pane_id}#"
  let guest ← c.createSession { name := first, command := cat }
  let created ← c.newWindow main { name := some first, command := cat }
  let before ← c.snapshot
  verify (before.sessions.any fun s => s.id == guest.session.id && s.name == first)
    "session creation expanded a name"
  verify (before.windows.any fun win => win.id == created.window.id && win.name == first)
    "window creation expanded a name"
  c.renameSession guest.session other
  c.renameWindow w other
  let after ← c.snapshot
  verify (after.sessions.any fun s => s.id == guest.session.id && s.name == other)
    "session rename expanded a name"
  verify (after.windows.any fun win => win.id == w.id && win.name == other)
    "window rename expanded a name"
  if c.daemon.version != .stable 7 then
    let child ← c.splitPane p { command := cat }
    let moved ← c.breakPane child (some first)
    verify ((← c.snapshot).windows.any fun win => win.id == moved.id && win.name == first)
      "break-pane added an extra hash"
  let _ ← c.raw #["rename-window", "-t", w.id.render, "raw-#S"]
  verify ((← c.snapshot).windows.any fun win => win.id == w.id && win.name == "raw-main")
    "explicit FORMAT on a literal native command changed"

/--
tmux can resolve a vacant index as a window name or name prefix. The window ID
still matches after a move within the session, so also check the observed slot.
-/
private def vacantSlot (c : Connection) : Scenario Unit := do
  let s ← c.snapshot
  let base ← c.windowRef s ⟨0⟩
  let guest ← c.createSession { name := "guest", command := cat }
  c.linkWindow base guest.session 7
  let original ← slot c guest.session.id 7
  c.moveWindow original guest.session 12
  let expected := s!"{guest.session.id}:7"
  for name in ["7", "7-edit"] do
    c.renameWindow base name
    let before ← c.snapshot
    stale "unlink by numeric name" expected (c.unlinkWindow original)
    stale "move by numeric name" expected (c.moveWindow original guest.session 20)
    let after ← c.snapshot
    verify (after.windowLinks.toArray == before.windowLinks.toArray)
      "a stale index changed a live placement"
  let current ← slot c guest.session.id 12
  c.unlinkWindow current
  verify ((← c.snapshot).windowsLinkedTo guest.session.id |>.none (·.id == base.id))
    "the refreshed placement was not removed"

/-- Move and relink physical windows without confusing a changed index with a changed identity. -/
private def topology (c : Connection) : Scenario Unit := do
  let s ← c.snapshot
  let main ← c.sessionRef s ⟨0⟩
  let base ← c.windowRef s ⟨0⟩
  let first ← c.paneRef s ⟨0⟩
  let guest ← c.createSession { name := "guest", command := cat }
  c.renameSession guest.session "observer"
  let extra ← c.newWindow main { name := some "scratch", index := some 8, command := cat }
  c.renameWindow extra.window "aux"
  let named ← c.snapshot
  verify (named.sessions.any (fun row => row.id == guest.session.id && row.name == "observer"))
    "session rename"
  verify (named.windows.any (fun row => row.id == extra.window.id && row.name == "aux"))
    "window rename"
  c.linkWindow base guest.session 7
  let original ← slot c guest.session.id 7
  c.unlinkWindow original
  let once ← c.snapshot
  verify ((once.sessionsContaining first.id).size == 1) "unlink removed the window"
  let source ← slot c main.id 8
  c.moveWindow source guest.session 7
  verify ((← slot c guest.session.id 7).window.id == extra.window.id) "move-window target"
  let changed ← (c.unlinkWindow original).toBaseIO
  verify (changed matches .error (.stale _)) "removed a reused slot"
  verify ((← slot c guest.session.id 7).window.id == extra.window.id) "replacement disappeared"
  c.linkWindow extra.window main 8
  c.killWindow extra.window
  let gone ← c.snapshot
  verify (!gone.has extra.window.id && gone.windowLinks.none (·.windowId == extra.window.id))
    "kill-window"
  let right ← c.splitPane first { placement := .right, command := cat }
  c.movePane right guest.pane .above
  let moved ← c.snapshot
  verify ((moved.sessionsContaining right.id).first?.map (·.id) == some guest.session.id)
    "move-pane changed identity"
  c.killSession guest.session
  let survived ← c.snapshot
  verify (survived.has first.id && !survived.has right.id && !survived.has guest.session.id)
    "kill-session"

/--
Exercise the exact break and name defects on 3.7 and verify behavior on neighboring releases.
-/
private def breakAndName (c : Connection) : Scenario Unit := do
  let p ← initialPane c
  let s ← c.snapshot
  let w ← c.windowRef s ⟨0⟩
  let session ← c.sessionRef s ⟨0⟩
  for name in [some "separated", none] do
    let right ← c.splitPane p { command := cat }
    if c.daemon.version == .stable 7 then
      refused c (c.breakPane right name) "break-pane-misnames-windows"
      refused c (c.raw #["breakp", "-ds%1"]) "break-pane-misnames-windows"
      verify (((← c.snapshot).panesIn w.id).size == 2) "3.7 break moved a pane"
      c.killPane right
    else
      let out ← c.breakPane right name
      let next ← c.snapshot
      verify ((next.panesIn out.id).first?.map (·.id) == some right.id) "break changed pane ID"
      let actual := (next.windows.filter (·.id == out.id)).first?.map (·.name)
      match name with
      | some value => verify (actual == some value) "break lost name"
      | none => verify (actual.any (!·.isEmpty)) "break lacks default name"
      c.killWindow out
  if c.daemon.version == .stable 7 then
    for text in ["a:b", "a.b"] do
      refused c (c.renameWindow w text) "name-separators-rejected"
      refused c (c.renameSession session text) "name-separators-rejected"
      refused c (c.newWindow session { name := some text }) "name-separators-rejected"
      refused c (c.createSession { name := text }) "name-separators-rejected"
      refused c (c.rawBatch #[#["renamew", "-t@0", "changed"],
        #["neww", "-dn" ++ text]]) "name-separators-rejected"
    verify ((← c.snapshot).windows.first?.map (·.name) == s.windows.first?.map (·.name))
      "refusal after rename"
  else
    c.renameWindow w "a.b:c"
    verify ((← c.snapshot).windows.first?.map (·.name) == some "a.b:c") "native window name"
  if c.daemon.version == .stable 4 then
    refused c (c.raw #["splitw", "-dhp40", "-t%0"]) "split-window-percent-size"

/-- Check intentional repetitions, unique targets and the receipt after a failed dependent step. -/
private def plans (c : Connection) : Scenario Unit := do
  let p ← initialPane c
  let opts : SplitOptions := { command := cat }
  let bad : Plan := ⟨p, #[.split opts, .text "invalid\x00"]⟩
  let before ← c.clientCount
  verify ((← (bad.run c).toBaseIO) matches .error (.invalid _)) "plan accepted NUL"
  verify ((← c.clientCount) == before) "late plan rejection"
  c.setHook .global .afterSplitWindow "kill-pane -t %1"
  let (created, sent) ← c.splitAndSend p opts "gone"
  verify (created.id.value == 1 && (sent matches .error (.stale _))) "split result lost"
  c.unsetHook .global .afterSplitWindow
  let new ← c.splitPane p opts
  verify (new.id.value == 2) "uncertain split was replayed"
  let snapshot ← c.snapshot
  let repeated : Selection Pane := ⟨snapshot, snapshot.panes.toArray ++ snapshot.panes.toArray⟩
  let records ← c.applyTo repeated #[.text "a", .text "a", .keys #[.enter]]
  verify (records.size == 2 && records.all (fun r => r.failure?.isNone && r.results.size == 3))
    "frozen targets and repeated steps"
  let _ ← c.waitForText p "aa\naa"
  let _ ← c.waitForText new "aa\naa"
  c.killPane p
  let stopped ← c.applyTo repeated #[.title "skipped"]
  verify (stopped.size == 1 && stopped.all (·.failure?.isSome)) "stop policy"
  let continued ← c.applyTo repeated #[.title "sent"] .continueBatch
  verify (continued.size == 2 && continued.back?.any (·.failure?.isNone)) "continue policy"
  verify (((← c.snapshot).findPane? new.id).map (·.title) == some "sent") "last target"
  let raw ← c.rawBatch #[#["set", "-g", "@run", "x"], #["set", "-ag", "@run", "x"]]
  verify (raw.size == 2 && raw.all (·.isOk)) "native batch status"
  verify ((← c.getOption .globalSession "@run") == some "xx") "intentional repeated commands"

/-- Verify idempotent {name}`Connection.ensureSession` and {name}`Connection.ensureWindow`. -/
private def ensureLifecycle (c : Connection) : Scenario Unit := do
  let s1 ← c.ensureSession { name := "ensured", command := cat }
  verify (s1.status == .created) "first ensureSession should create"
  let s2 ← c.ensureSession { name := "ensured", command := cat }
  verify (s2.status == .reused && s2.value.session.id == s1.value.session.id)
    "second ensureSession should reuse"
  let w1 ← c.ensureWindow s1.value.session "build" { command := cat }
  verify (w1.status == .created) "first ensureWindow should create"
  let _ ← c.splitPane w1.value.pane { command := cat }
  let w2 ← c.ensureWindow s1.value.session "build" { command := cat }
  verify (w2.status == .reused && w2.value.window.id == w1.value.window.id)
    "second ensureWindow should reuse even after split"
  c.killSession s1.value.session

/-- Exercise movement, deletion boundaries, plan receipts and exact version workarounds. -/
public def lifecycle : Suite Unit := do
  scenario topology
  scenario vacantSlot
  scenario literalNames
  scenario destinations
  scenario breakAndName
  scenario plans
  scenario ensureLifecycle

end Tests
