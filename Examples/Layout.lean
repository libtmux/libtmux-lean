import Tmux

/-! Save and restore a tiled window on a private server. -/

open Tmux

/-- Checks that restoration recovers the original split direction. -/
private def restore (c : Connection) : TmuxIO Nat := do
  let graph ← c.snapshot
  let pane ← TmuxIO.ofExcept (graph.panes.one.mapError Error.selection)
  let first ← c.paneRef graph pane.id
  let window ← c.windowRef graph pane.windowId
  let _ ← c.splitPane first {
    placement := .right
    command := .program "/bin/cat" #["-u"]
  }
  let saved ← c.windowLayout window
  c.selectLayout window .evenVertical
  c.applyLayout window saved.source
  let restored ← c.windowLayout window
  unless restored.source == saved.source do
    throw (.protocol "unexpected layout after restore")
  return restored.panes.size

/-- Prints the restored pane count after server cleanup. -/
def main : IO Unit := do
  let n ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } restore
  IO.println s!"Restored {n} panes"
