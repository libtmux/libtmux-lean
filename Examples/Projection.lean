import Tmux

/-! Read pane IDs and widths through a second, borrowed connection. -/

open Tmux

/-- Both columns come from the same contextual pane listing. -/
private def sizes : Format.Schema .panes (PaneId × Nat) :=
  Prod.mk <$> Format.paneId <*> Format.paneWidth

/-- The original owner can read the pane after the borrower returns. -/
private def measurePane (owner : Connection) : TmuxIO String := do
  let rows ← withConnection { endpoint := owner.endpoint } fun guest =>
    guest.project sizes
  let #[(id, width)] := rows
    | throw (.invalid "expected a single pane occurrence")
  let snapshot ← owner.snapshot
  let some pane := snapshot.findPane? id | throw (.stale id.render)
  unless pane.width == width do throw (.observation "pane resized")
  return s!"{id} spans {width} cells"

/-- Use an owned server to run the borrowing example in isolation. -/
def main : IO Unit := do
  let result ← TmuxIO.run <| withPrivateServer {
    width := 180, command := .program "/bin/cat" #["-u"]
  } measurePane
  IO.println result
