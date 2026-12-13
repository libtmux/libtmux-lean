import Tmux

/-! Reuse a checked request and compare two independent observations. -/

open Tmux

/-- Checks the effect of a title change with a second fetch. -/
private def labelFromQuery (c : Connection) (request : Query Pane) :
    TmuxIO String := do
  let rows ← request.fetch c
  let pane ← TmuxIO.ofExcept (rows.one.mapError Error.selection)
  let target ← c.paneRef rows.snapshot pane.id
  c.setPaneTitle target "wide"
  let after ← request.fetch c
  let current ← TmuxIO.ofExcept (after.one.mapError Error.selection)
  return current.title

/-- Runs the same saved request twice on a private server. -/
def main : IO Unit := do
  let wide := PanePred.natAtLeast .width 100
  let request := Query.panes (.both (.boolIs .active true) wide)
  let saved ← IO.ofExcept request.encode
  let query ← IO.ofExcept (Query.decode saved)
  let title ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun c => labelFromQuery c query
  IO.println title
