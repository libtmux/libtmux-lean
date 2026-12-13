import Tmux

/-! Send input after a split, then label both panes in a batch. -/

open Tmux

/-- Keep the new pane ID if a later step fails. -/
private def send (c : Connection) : TmuxIO PaneId := do
  let before ← c.snapshot
  let row ← TmuxIO.ofExcept (before.panes.one.mapError Error.selection)
  let start ← c.paneRef before row.id
  let split : SplitOptions := {
    placement := .right
    size := .percent (Percent.ofNat 40 (by decide))
    command := .program "/bin/cat" #["-u"]
  }
  let plan : Plan := ⟨start, #[.split split, .text "-status;", .keys #[.enter]]⟩
  let report ← plan.run c
  if let some e := report.failure? then
    if report.current.id != start.id then
      TmuxIO.ofIO (IO.eprintln s!"Created {report.current.id} before failure")
    throw e
  let _ ← c.waitForText report.current "-status;\n-status;"
  return report.current.id

/-- Check each attempted target and read the two titles back from tmux. -/
private def labelBoth (c : Connection) : TmuxIO Nat := do
  let rows := (← c.snapshot).panes
  let reports ← c.applyTo rows #[.title "ready"]
  for report in reports do
    if let some e := report.failure? then throw e
  let after ← c.snapshot
  unless reports.size == 2 && after.panes.size == 2 &&
      after.panes.all (·.title == "ready") do
    throw (.protocol "expected two labeled panes")
  return reports.size

/-- Report the echoed input and batch size after the server stops. -/
def main : IO Unit := do
  let (pane, count) ← TmuxIO.run <| withPrivateServer {
    width := 180, command := .program "/bin/cat" #["-u"]
  } fun c => do
    let pane ← send c
    return (pane, ← labelBoth c)
  IO.println s!"Echo observed in {pane}"
  IO.println s!"Labeled {count} panes"
