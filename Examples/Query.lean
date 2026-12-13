import Tmux

open Tmux

private def labelFromQuery (c : Connection) (request : Query Pane) : TmuxIO String := do
  let rows ← request.fetch c
  let pane ← TmuxIO.ofExcept (rows.one.mapError Error.selection)
  let target ← c.paneRef rows.snapshot pane.id
  c.setPaneTitle target "wide"
  let after ← request.fetch c
  let current ← TmuxIO.ofExcept (after.one.mapError Error.selection)
  return current.title

/-- Save a request, decode it, then fetch before and after a mutation. -/
def main : IO Unit := do
  let request := Query.panes (.both (.boolIs .active true) (.natAtLeast .width 100))
  let saved ← IO.ofExcept request.encode
  let query ← IO.ofExcept (Query.decode saved)
  let title ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun c => labelFromQuery c query
  IO.println title
