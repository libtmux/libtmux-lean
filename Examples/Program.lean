import Tmux

/-! Run a program in its own pane and read how it ended. -/

open Tmux

/-- Print each argument on its own row, then leave with status 7. -/
private def script : String := "printf '%s\\n' \"$@\"; exit 7"

/-- Name an exit the way a shell user reads it. -/
private def describe : OwnedProgram.Exit → String
  | .exited status => s!"exit status {status}"
  | .signaled signal => s!"signal {signal.name.getD "unnamed"}"

/-- Run one program to its end, stop a second one and count the panes left. -/
private def demo (c : Connection) : TmuxIO (Array String) := do
  let session ← c.oneSessionRef (← c.snapshot).sessions
  let first ← c.runProgram session
    #["/bin/sh", "-c", script, "sh", "two words", "$HOME", "", "end;"]
  let printed ← TmuxIO.ofExcept first.output.text
  let second ← c.withProgram session #["sleep", "600"] fun program => do
    program.terminate
    program.wait
  let panes := (← c.snapshot).panes.size
  return #[s!"First program: {describe first.exit}",
    printed.trimAsciiEnd.toString, s!"Second program: {describe second}",
    s!"Panes left: {panes}"]

/-- Print both exits after the private server has stopped. -/
def main : IO Unit := do
  let lines ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } demo
  for line in lines do IO.println line
