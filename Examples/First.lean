import Tmux

open Tmux

/-- Print the number of active panes in one fresh private server. -/
def main : IO Unit := do
  let count ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun connection => do
    let snapshot ← connection.snapshot
    return (snapshot.panes.filter (·.active)).size
  IO.println count
