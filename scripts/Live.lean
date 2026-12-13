/-! Compile the Linux subreaper in a fresh directory, then run each test in its own
process tree. This script runs from the checkout and never links the library. -/

open System

private def run (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) (cwd : Option FilePath := none) : IO Unit := do
  let rc ← (← IO.Process.spawn { cmd, args, env, cwd, stdin := .null }).wait
  unless rc == 0 do throw (IO.userError s!"{cmd} {args} exited with {rc}")

private def compile (dir : FilePath) : IO String := do
  let root := (← IO.Process.run { cmd := "lean", args := #["--print-prefix"] }).trimAscii.toString
  let lib := root ++ "/lib/lean"
  let src := (dir / "supervisor.c").toString
  let exe := (dir / "supervisor").toString
  run "lean" #["-DwarningAsError=true", "-c", src, "scripts/Supervisor.lean"]
  run "cc" #["-include", "sys/prctl.h", "-include", "sys/wait.h", "-include", "errno.h",
    "-I", root ++ "/include", src, "-L", lib, "-Wl,-rpath," ++ lib, "-lleanshared", "-o", exe]
  return exe

private def matrix (exe release : String) (cross : List String) : IO Unit := do
  let poison := #["TMUX", "TMUX_PANE", "LIBTMUX_SOCKET", "LIBTMUX_SOCKET_NAME",
    "LIBTMUX_SOCKET_PATH"].map (·, some "poison")
  let check := fun args => run exe (#["--expect", release, "--"] ++ args) poison
  check #[]
  check (#["lean", "--run", "scripts/Replacement.lean"] ++ (cross.filter (· != "")).toArray)
  if release != "3.3" then
    check #["lake", "env", "lean", "--run", "Examples/Linked.lean"]
  if release == "3.3a" || release == "3.8a" then
    for name in ["Query", "Commands", "Layout"] do
      check #["lake", "env", "lean", "--run", s!"Examples/{name}.lean"]
    check #[".lake/build/bin/tmuxTests", "process"]

private def installed (exe : String) (dir : FilePath) : IO Unit := do
  let check := fun args => run exe (#["--"] ++ args) #[] (some dir)
  check #[".lake/build/bin/downstream"]
  for name in ["Query", "Commands", "Layout"] do
    check #["lake", "env", "lean", "--run", s!".lake/packages/libtmux/Examples/{name}.lean"]

private def negative (exe script diagnostic : String) : IO Unit := do
  let result ← IO.Process.output {
    cmd := exe, args := #["--", "/bin/sh", "-c", script] }
  unless result.exitCode != 0 && result.stderr.contains diagnostic do
    throw (IO.userError s!"expected {diagnostic}, got {result.stdout} {result.stderr}")
  IO.println s!"Confirmed failure with {diagnostic}"

private def selfTest (exe : String) : IO Unit := do
  negative exe "touch \"$TMPDIR/leftover\"" "leaked files"
  negative exe "sleep 20 >/dev/null 2>&1 &" "after cleanup #[]"
  negative exe "exit 71" "exited with 71"

/-- Run a single test, a release cell, or the examples in an installed consumer. -/
def main (args : List String) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let exe ← compile dir
    match args with
    | ["self-test"] => selfTest exe
    | "matrix" :: release :: cross => matrix exe release cross
    | ["installed", dir] => installed exe dir
    | rest => run exe rest.toArray
