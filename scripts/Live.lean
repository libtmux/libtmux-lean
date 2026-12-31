import Lean.Data.Json

/-! Compile the Linux subreaper in a fresh directory, then run each test in its own
process tree. This script runs from the checkout and never links the library. -/

open System

/-- Inherit the test log but close stdin. Surface a nonzero exit to the calling CI step. -/
private def run (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) (cwd : Option FilePath := none) : IO Unit := do
  let rc ← (← IO.Process.spawn { cmd, args, env, cwd, stdin := .null }).wait
  unless rc == 0 do throw (IO.userError s!"{cmd} {args} exited with {rc}")

/-- Build the Linux supervisor against the selected Lean runtime and the host's kernel headers. -/
private def compile (dir : FilePath) : IO String := do
  let root := (← IO.Process.run { cmd := "lean", args := #["--print-prefix"] }).trimAscii.toString
  let lib := root ++ "/lib/lean"
  let src := (dir / "supervisor.c").toString
  let exe := (dir / "supervisor").toString
  run "lean" #["-DwarningAsError=true", "-c", src, "scripts/Supervisor.lean"]
  run "cc" #["-include", "sys/prctl.h", "-include", "sys/wait.h", "-include", "errno.h",
    "-I", root ++ "/include", src, "-L", lib, "-Wl,-rpath," ++ lib, "-lleanshared", "-o", exe]
  return exe

/-- Examples that call an API whose first release is above the floor, with the ID of the
capability that names the release in the manifest. -/
private def gated : List (String × String) := [("Program", "program-owned")]

/-- Read a capability's first release from the manifest that ships with the examples. -/
private def since (manifest : FilePath) (id : String) : IO String := do
  let data ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile manifest))
  for item in ← IO.ofExcept (data.getObjValAs? (Array Lean.Json) "capabilities") do
    if (item.getObjValAs? String "id").toOption == some id then
      return ← IO.ofExcept (item.getObjValAs? String "since")
  throw (IO.userError s!"no capability {id} in {manifest}")

/-- Whether one stable release is older than another, such as 3.6b and 3.7. The two
numbers decide first and the patch letter breaks a tie. -/
private def older (release first : String) : IO Bool := do
  let key := fun (text : String) => do
    let parsed : Option (Nat × Nat × String) := do
      let [major, rest] := text.splitOn "." | none
      let digits := rest.takeWhile Char.isDigit
      return (← major.toNat?, ← digits.toString.toNat?,
        (rest.drop digits.utf8ByteSize).toString)
    let some found := parsed | throw (IO.userError s!"unexpected release {repr text}")
    return found
  let (a, b, c) ← key release
  let (x, y, z) ← key first
  return a < x || (a == x && (b < y || (b == y && c < z)))

/--
Check the supervised program's entire stdout after the supervisor's one identification line.
Installed examples read both files from the Git dependency. A reader copying a new program
from the README needs the current output block, even when using an earlier dependency.
On a release older than a gated example needs, require the library's refusal instead: no
output, the capability's ID with the release, and a supervisor that found nothing left.
-/
private def exampleRun (exe name : String) (flags : Array String)
    (env : Array (String × Option String)) (cwd : Option FilePath := none)
    (built : Bool := false) (outputFile : Option FilePath := none) : IO Unit := do
  let dir : FilePath := if cwd.isSome then ".lake/packages/libtmux/Examples" else "Examples"
  let output := outputFile.getD (dir / (name ++ ".expected"))
  let expected ← IO.FS.readFile (cwd.getD "." / output)
  let args := if built then #[".lake/build/bin/downstream"]
    else #["lake", "env", "lean", "--run", (dir / (name ++ ".lean")).toString]
  let result ← IO.Process.output { cmd := exe, args := flags ++ args, cwd, env }
  IO.print result.stdout
  IO.eprint result.stderr
  let first :: rest := result.stdout.splitOn "\n" | throw (IO.userError "no supervisor output")
  if let some id := gated.lookup name then
    -- The supervisor's line ends with the release in parentheses.
    let release := (((first.splitOn "(").getLast?.getD "").dropEnd 1).toString
    let manifest : FilePath :=
      if cwd.isSome then ".lake/packages/libtmux/capabilities.json" else "capabilities.json"
    let needs ← since (cwd.getD "." / manifest) id
    if ← older release needs then
      let refusal := s!"{id} unavailable on tmux {release}"
      unless rest == [""] && result.stderr.contains refusal &&
          result.stderr.contains "exited with 1" do
        throw (IO.userError s!"{name} exited with {result.exitCode}, expected {repr refusal}")
      IO.println s!"{name} needs tmux {needs} and was refused as expected"
      return
  unless result.exitCode == 0 && first.startsWith "Testing " &&
      String.intercalate "\n" rest == expected do
    throw (IO.userError s!"{name} exited with {result.exitCode}, expected {repr expected}")

/-- Discover checkout and installed examples separately so a new recipe cannot skip a live run. -/
private def examples (dir : FilePath) : IO (Array String) := do
  let mut names := #[]
  for entry in ← dir.readDir do
    if entry.path.extension == some "lean" then
      let some name := entry.path.fileStem | throw (IO.userError "missing example name")
      names := names.push name
  unless names.contains "Linked" && names.contains "First" do
    throw (IO.userError "missing the first or linked example")
  return names.qsort (· < ·)

/--
Poison the ambient selectors and test each supported daemon with its own client.
An alternate client adds a separate replacement test. Plain 3.3 needs that client
because the library refuses to start or connect with a 3.3 executable.
-/
private def matrix (exe release : String) (cross : List String) : IO Unit := do
  let poison := #["TMUX", "TMUX_PANE", "LIBTMUX_SOCKET", "LIBTMUX_SOCKET_NAME",
    "LIBTMUX_SOCKET_PATH"].map (·, some "poison")
  let flags := #["--expect", release, "--"]
  let check := fun args => run exe (flags ++ args) poison
  check #[]
  let clients := cross.filter (· != "")
  if clients.length > 1 then throw (IO.userError "expected at most one alternate client")
  let witness := #["lean", "--run", "scripts/Replacement.lean"]
  if release != "3.3" then check witness
  if release == "3.3" || !clients.isEmpty then check (witness ++ clients.toArray)
  if release != "3.3" then
    exampleRun exe "Linked" flags poison
    check #["lake", "env", "lean", "--run", "scripts/Compare.lean"]
    exampleRun exe "Control" flags poison
  if release == "3.3a" || release == "3.8a" then
    for name in ← examples "Examples" do
      if name != "Linked" && name != "Control" then exampleRun exe name flags poison
    check #[".lake/build/bin/tmuxTests", "process"]
    check #["lake", "env", "lean", "--run", "scripts/Stress.lean"]

/-- Launch only installed downstream code and isolate each example in a fresh process tree. -/
private def installed (exe : String) (dir : FilePath) : IO Unit := do
  let root : FilePath := ".lake/packages/libtmux"
  for name in ← examples (dir / root / "Examples") do
    exampleRun exe name #["--"] #[] (some dir) (name == "Linked")
  run exe #["--", "lake", "env", "lean", "--run", (root / "scripts/Stress.lean").toString]
    #[] (some dir)

/-- Require a supervisor failure with the expected diagnostic before trusting a cleanup test. -/
private def negative (exe script diagnostic : String) : IO Unit := do
  let result ← IO.Process.output {
    cmd := exe, args := #["--", "/bin/sh", "-c", script] }
  unless result.exitCode != 0 && result.stderr.contains diagnostic do
    throw (IO.userError s!"expected {diagnostic}, got {result.stdout} {result.stderr}")
  IO.println s!"Confirmed failure with {diagnostic}"

/-- Leave a file and an adopted child in separate sandboxes, then test a failing process exit. -/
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
    | ["readme", dir] => exampleRun exe "Main" #["--"] #[] (some dir) true (some "Main.expected")
    | rest => run exe rest.toArray
