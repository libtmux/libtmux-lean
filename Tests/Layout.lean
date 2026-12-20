module

public import Tests.Scenario

/-! Independent legacy and JSON observations, plus real window restoration. -/

open Tmux
namespace Tests

/--
Use a captured version 2 leaf with explicit focus and native index as an independent fixture.
-/
private def single := "{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0," ++
  "\"a\":true,\"i\":0,\"I\":\"%0\"}}"

/-- Exercise both wire formats without a daemon. -/
public def layoutCodec : Suite Unit := do
  let legacy ← must (Layout.parse "b25d,80x24,0,0,0")
  check (legacy.encoding == .legacy && legacy.panes.size == 1) "legacy single tile"
  check (legacy.placement? ⟨0⟩ == some (.tiled ⟨80, 24, 0, 0⟩)) "legacy geometry"
  check (legacy.placement? ⟨42⟩ == none) "absent layout pane"
  let tree := "80x24,0,0{40x24,0,0,0,39x24,41,0[39x12,41,0,1,39x11,41,13,2]"
  let nested ← must (Layout.parse ("d67e," ++ tree ++ "}"))
  check (nested.panes.size == 3 && nested.floating.isEmpty) "nested partition"
  let old ← must (Layout.parse ("d778," ++ tree ++ ",40x6,4,2,3}<40x6,4,2,3>"))
  check (old.panes.size == 4 && old.floating.size == 1) "legacy float counted twice"
  check (old.placement? ⟨3⟩ == some (.floating ⟨40, 6, 4, 2⟩ 0)) "3.7 floating geometry"
  let current ← must (Layout.parse single)
  check (current.encoding == .json && current.placement? ⟨0⟩ == legacy.placement? ⟨0⟩)
    "JSON and legacy tile geometry"
  let first := "{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"i\":0,\"I\":\"%0\"}"
  let second := "{\"t\":\"p\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"i\":1,\"I\":\"%1\"}"
  let two := "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[" ++
    first ++ "," ++ second ++ "]}}"
  check ((← must (Layout.parse two)).panes.size == 2) "valid JSON split"
  for bad in ["", "80x24,0,0,0", "bad!,80x24,0,0,0", "b25d,81x24,0,0,0",
      "b25d,80x24,0,0,0\n", single ++ "x", single.replace "%0" "@0",
      single.replace "\"V\":2" "\"V\":1", single.replace "\"V\":2" "\"V\":2,\"V\":2",
      single.replace "\"L\"" "\"other\":3,\"L\"", single.replace "80" "0",
      single.replace "80" "10001", single.replace "true" "1",
      single.replace "\"i\":0" "\"i\":0,\"z\":1", two.replace "%1" "%0",
      two.replace "\"i\":1" "\"i\":0", two.replace "\"i\":1" "\"i\":2",
      two.replace "41" "40", two.replace "41" "42", two.replace "39" "40",
      String.ofList (List.replicate 65537 'x')] do
    check (!(Layout.parse bad).isOk) "accepted malformed layout"

/-- Change the split axis, restore it, then replace a pane and check that restoration refuses. -/
private def restore (c : Connection) : Scenario Unit := do
  let s ← c.snapshot
  let w ← c.windowRef s ⟨0⟩
  let p ← c.paneRef s ⟨0⟩
  let first ← c.windowLayout w
  let json := c.supports .jsonLayout
  verify ((first.encoding == .json) == json && first.panes.size == 1) "layout version"
  if !json then
    refused c (c.applyLayoutSource w single) (.capability .jsonLayout)
    refused c (c.raw #["selectl", "-t@0", single]) (.capability .jsonLayout)
  if c.supports .rejectMissingChecksum then
    let before ← c.clientCount
    verify ((← (c.applyLayoutSource w "80x24,0,0,0").toBaseIO) matches .error (.invalid _))
      "missing checksum"
    verify ((← c.clientCount) == before) "sent malformed legacy layout"
  else
    for text in ["80x24,0,0,0", "80x8,0,0,0", "missing-checksum"] do
      refused c (c.applyLayoutSource w text) (.capability .rejectMissingChecksum)
    refused c (c.raw #["selectl", "-t@0", "80x24,0,0,0"]) (.capability .rejectMissingChecksum)
  let launches ← c.clientCount
  verify ((← (c.applyLayoutSource w "b25d,80x25,0,0,0").toBaseIO) matches .error (.invalid _))
    "bad checksum accepted"
  verify ((← (c.raw #["selectl", "-t@0", first.source]).toBaseIO) matches .error (.invalid _))
    "literal bypassed target mapping"
  verify ((← c.clientCount) == launches) "invalid layout dispatched"
  let side ← c.splitPane p { placement := .right, command := cat }
  let lower ← c.splitPane side { placement := .below, command := cat }
  let desired ← c.windowLayout w
  verify (desired.panes.size == 3) "split tree"
  c.selectLayout w .evenVertical
  let vertical ← c.windowLayout w
  verify (vertical.source != desired.source) "layout did not change"
  c.applyLayout w desired
  let restored ← c.windowLayout w
  verify (restored.source == desired.source) "did not restore native layout"
  c.killPane lower
  let other ← c.splitPane side { command := cat }
  verify (other.id != lower.id) "replacement ID"
  let changed ← c.windowLayout w
  verify ((← (c.applyLayout w desired).toBaseIO) matches .error (.stale _))
    "layout assigned an unrelated pane"
  verify ((← c.windowLayout w).source == changed.source) "stale restore had an effect"

/-- Compare the decoded stack against native coordinates and test modal eligibility separately. -/
private def floating (c : Connection) : Scenario Unit := do
  let s ← c.snapshot
  let w ← c.windowRef s ⟨0⟩
  let p ← c.paneRef s ⟨0⟩
  let modalWidth := Prod.mk <$> Format.paneWidth <*> Format.paneModal
  if !c.daemon.version.atLeast (.stable 8) then
    refused c (c.project Format.paneModal) (.native .modalPanes)
    refused c (c.project modalWidth) (.native .modalPanes)
    refused c (c.project (Prod.snd <$> Format.paneModal)) (.native .modalPanes)
  if !c.daemon.version.atLeast (.stable 7) then
    refused c (c.newFloatingPane p cat) (.native .floatingPanes)
    refused c (c.raw #["newp", "-dt%0"]) (.native .floatingPanes)
    refused c (c.isModal p) (.native .modalPanes)
    return
  let f ← c.newFloatingPane p cat
  let layout ← c.windowLayout w
  verify (layout.floating.size == 1 && layout.panes.size == 2) "floating leaf count"
  let some (.floating rect 0) := layout.placement? f.id
    | throw (Error.invalid "floating layer")
  let format := "#{pane_floating_flag}:#{pane_width}x#{pane_height}:#{pane_left}:#{pane_top}"
  let value ← c.raw #["display-message", "-p", "-t", f.id.render, format]
  verify (value.stdout == s!"1:{rect.width}x{rect.height}:{rect.left}:{rect.top}\n".toUTF8)
    "native floating bounds"
  if c.supports .jsonLayout then
    verify (!(← c.isModal f)) "ordinary float reported as modal"
    c.applyLayout w layout
    verify ((← c.windowLayout w).placement? f.id == some (.floating rect 0))
      "lost a floating pane during JSON restoration"
    let modal ← c.newFloatingPane p cat true
    let next ← c.windowLayout w
    verify (next.floating.map (·.pane.id) == #[modal.id, f.id]) "stack order"
    verify ((← c.isModal modal) && !(← c.isModal f)) "modal flag"
    verify (next.placement? modal.id matches some (.floating _ 0)) "modal geometry"
    let observed ← c.project modalWidth
    verify (observed.any (fun (n, id, enabled) => n > 0 && id == modal.id && enabled))
      "composed modal field"
    verify (observed.any (fun (_, id, enabled) => id == f.id && !enabled)) "non-modal field"
  else
    refused c (c.newFloatingPane p cat true) (.native .modalPanes)
    refused c (c.isModal f) (.native .modalPanes)
    refused c (c.raw #["newp", "-Ot%0"]) (.native .modalPanes)
    refused c (c.applyLayout w layout) (.native .restoreLegacyFloatingLayout)

/-- Restore checked layouts and observe independent floating and modal state. -/
public def layouts : Suite Unit := do
  scenario restore
  scenario floating

end Tests
