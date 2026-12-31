import Tmux

/-! Run a program in its own pane and read how it ended. -/

open Tmux

/-- Print each argument on its own row, then keep running. -/
private def script : String := "printf '%s\\n' \"$@\"; exec sleep 600"

/-- Name an exit the way a shell user reads it. -/
private def describe : OwnedProgram.Exit → String
  | .exited status => s!"exit status {status}"
  | .signaled signal => s!"signal {signal.name.getD "unnamed"}"

/-- Run one program to its end, then read and stop a second one. -/
private def demo (c : Connection) : TmuxIO (Array String) := do
  let session ← c.oneSessionRef (← c.snapshot).sessions
  let first ← c.runProgram session #["/bin/sh", "-c", "exit 7"]
  let words :=
    #["/bin/sh", "-c", script, "sh", "two words", "$HOME", "", "end;"]
  let (printed, second) ← c.withProgram session words fun program => do
    let _ ← c.waitForText program.pane "end;"
    let printed ← TmuxIO.ofExcept (← program.collect).text
    program.terminate
    return (printed, ← program.wait)
  let panes := (← c.snapshot).panes.size
  return #[s!"First program: {describe first.exit}", "Second program printed:",
    printed.trimAsciiEnd.toString, s!"Second program: {describe second}",
    s!"Panes left: {panes}"]

/-- Print both exits after the private server has stopped. -/
def main : IO Unit := do
  let lines ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } demo
  for line in lines do IO.println line
