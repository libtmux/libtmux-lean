import Tmux

/-! Keep a successful split when a later send fails. -/

open Tmux

/-- Reports the new ID on failure and waits for both echoes on success. -/
private def send (c : Connection) : TmuxIO PaneId := do
  let snapshot ← c.snapshot
  let row ← TmuxIO.ofExcept (snapshot.panes.one.mapError Error.selection)
  let target ← c.paneRef snapshot row.id
  let (right, sent) ← c.splitAndSend target {
    placement := .right
    size := .percent (Percent.ofNat 40 (by decide))
    command := .program "/bin/cat" #["-u"]
  } "-status;"
  match sent with
  | .error e =>
    TmuxIO.ofIO (IO.eprintln s!"Created {right.id} before input failed")
    throw e
  | .ok () =>
    c.sendKeys right #[.enter]
    let _ ← c.waitForText right "-status;\n-status;"
    return right.id

/-- Prints the ID only after observing the terminal and process echoes. -/
def main : IO Unit := do
  let pane ← TmuxIO.run <| withPrivateServer {
    width := 180, command := .program "/bin/cat" #["-u"]
  } send
  IO.println s!"Echo observed in {pane}"
