/-! One Linux test tree. Compile with {lit}`scripts/Live.lean` to use the three calls that
Lean's process API does not expose. Keep all direct and adopted children in scope. -/

open System

/-- Adopt descendants when their immediate parent exits so the test can verify their cleanup. -/
@[extern c inline "prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0)"]
private opaque supervise : BaseIO Int32

-- -1 means there are no children. Retry a signal interruption before reporting an error.
/--
Reap without blocking. Report zero for live children and a distinct result for an unexpected error.
-/
@[extern c inline "({ int p; do p = waitpid(-1, NULL, WNOHANG); \
  while (p < 0 && errno == EINTR); p < 0 && errno != ECHILD ? -2 : p; })"]
private opaque waitChild : BaseIO Int32

/-- Force-stop an unreaped adopted child selected from the supervisor's own process tree. -/
@[extern c inline "kill(#1, SIGKILL)"]
private opaque stop (pid : Int32) : BaseIO Int32

/-- Collect exited children, then read surviving PIDs from all supervisor threads. -/
private def living : IO (Array Int32) := do
  repeat
    let rc ← waitChild
    if rc == -1 then return #[]
    if rc == 0 then break
    if rc < -1 then throw (IO.userError "waitpid failed")
  let mut pids := #[]
  let tasks : FilePath := "/proc/self/task"
  for task in ← tasks.readDir do
    let children := task.path / "children"
    try
      for token in (← IO.FS.readFile children).trimAscii.toString.splitOn " " do
        if let some pid := token.toNat? then
          if pid > 1 && pid < 2147483648 then pids := pids.push pid.toInt32
    catch e =>
      if ← children.pathExists then throw e
  if pids.isEmpty && (← waitChild) != -1 then
    throw (IO.userError "unable to enumerate test children")
  return pids

/--
Allow a bounded grace period. Force cleanup of survivors and fail even if the second pass succeeds.
-/
private def reap : IO Unit := do
  let deadline := (← IO.monoMsNow) + 2000
  repeat
    if (← living).isEmpty then return
    if (← IO.monoMsNow) ≥ deadline then break
    IO.sleep 20
  let leaked ← living
  if leaked.isEmpty then return
  repeat
    let pids ← living
    if pids.isEmpty || (← IO.monoMsNow) ≥ deadline + 2000 then break
    -- The supervisor has no concurrent waiter. A child in this list still owns its PID.
    for pid in pids do discard (stop pid)
    IO.sleep 20
  throw (IO.userError s!"surviving processes {leaked}, after cleanup {← living}")

/-- Remove inherited endpoints and the binary override before starting any fixture. -/
private def clean : Array (String × Option String) :=
  #["TMUX", "TMUX_PANE", "LIBTMUX_SOCKET", "LIBTMUX_SOCKET_PATH", "LIBTMUX_SOCKET_NAME",
    "LIBTMUX_TEST_TMUX", "TMUX_TMPDIR", "LIBTMUX_TEST_SANDBOX"].map (·, none)

/-- Run a host utility with socket selectors cleared. Only use this for single-line answers. -/
private def get (cmd : String) (args : Array String) : IO String := do
  return (← IO.Process.run { cmd, args, env := clean }).trimAscii.toString

/-- Resolve a real tmux binary, unwrapping {lit}`mise` shims when {lit}`LIBTMUX_TEST_TMUX` is
unset. -/
private def resolveTmux : IO String := do
  let name := ((← IO.getEnv "LIBTMUX_TEST_TMUX").getD "").trimAscii.toString
  if !name.isEmpty then
    let path ← get "which" #[name]
    return (← IO.FS.realPath path).toString
  let path ← get "which" #["tmux"]
  let real := (← IO.FS.realPath path).toString
  let isMiseShim := (path.splitOn "/mise/shims/").length > 1 ||
    (FilePath.mk real).fileName == some "mise"
  if !isMiseShim then return real
  let resolved ←
    (IO.Process.output { cmd := "mise", args := #["which", "tmux"], env := clean }).toBaseIO
  match resolved with
  | .ok { exitCode := 0, stdout, .. } =>
    let candidate := stdout.trimAscii.toString
    if !candidate.isEmpty then
      let candReal := (← IO.FS.realPath candidate).toString
      if (FilePath.mk candReal).fileName != some "mise" then return candReal
  | _ => pure ()
  let system : FilePath := "/usr/bin/tmux"
  if ← system.pathExists then return (← IO.FS.realPath system).toString
  throw (IO.userError s!"tmux at {path} resolved to a mise shim; set LIBTMUX_TEST_TMUX")

/--
Checks the executable and directory ownership before a timed run with {lit}`-S`.
-/
private def check (root : FilePath) (expected : Option String) (seconds : Nat)
    (command : List String) : IO Unit := do
  let bin ← resolveTmux
  let sandbox := root / "tmp"
  let tmp := sandbox.toString
  discard (get "mkdir" #["-m", "700", tmp])
  let user ← get "id" #["-u"]
  for dir in [root.toString, tmp] do
    unless (← get "stat" #["-c", "%u:%a", dir]) == user ++ ":700" do
      throw (IO.userError "expected a private, owned directory")
  discard (get "ln" #["-s", bin, (root / "tmux").toString])
  let path := root.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
  let env := clean ++ #[("PATH", some path), ("TMPDIR", some tmp), ("TMUX_TMPDIR", some tmp),
    ("LIBTMUX_TEST_SANDBOX", some tmp), ("SHELL", some "/bin/sh"), ("LC_ALL", some "C.UTF-8")]
  let text ← IO.Process.run { cmd := "timeout", args := #["-k", "2", "5", bin, "-V"], env }
  let ["tmux", release] := text.trimAscii.toString.splitOn " "
    | throw (IO.userError s!"unexpected release {repr text}")
  unless text == s!"tmux {release}\n" && !release.isEmpty && expected.getD release == release do
    throw (IO.userError s!"client {release} does not match {expected}")
  IO.println s!"Testing {bin} ({release})"
  (← IO.getStdout).flush
  let args := if command.isEmpty then
      [".lake/build/bin/tmuxTests"] ++
        (if release == "3.3" then ["unsupported"] else ["live", release])
    else command
  let child ← IO.Process.spawn {
    cmd := "timeout", stdin := .null, env
    args := #["-k", "2", toString seconds] ++ args.toArray }
  let rc ← child.wait
  if rc != 0 then throw (IO.userError s!"{args} exited with {rc}")

/-- Run one test under supervision with no inherited socket selectors. -/
def main (args : List String) : IO Unit := do
  let (expected, args) := match args with
    | "--expect" :: version :: rest => (some version, rest)
    | rest => (none, rest)
  let (limit, args) := match args with
    | "--seconds" :: n :: rest => (some (n.toNat?.getD 0), rest)
    | rest => (none, rest)
  let cmd ← match args with
    | "--" :: rest => pure rest
    | [] => pure []
    | _ => throw (IO.userError "usage: [--expect VERSION] [--seconds N] [-- COMMAND ...]")
  let seconds := limit.getD (if cmd.isEmpty then 240 else 90)
  if seconds == 0 then throw (IO.userError "expected a positive timeout")
  if (← supervise) != 0 then throw (IO.userError "could not become a child subreaper")
  let dir : FilePath := ← get "mktemp" #["-d", "/tmp/lt.XXXXXXXX"]
  try
    try check dir expected seconds cmd
    finally
      reap
      let tmp := dir / "tmp"
      if ← tmp.isDir then
        let left ← tmp.readDir
        unless left.isEmpty do throw (IO.userError s!"leaked files {left.map (·.fileName)}")
  finally IO.FS.removeDirAll dir
