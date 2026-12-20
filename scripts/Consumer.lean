import Lean.Data.Json

/-! Exercise an immutable public Git dependency without access to the checkout's build. -/

open System Lean

/--
Match both the installed repository's origin and the dependency URL against the public source.
-/
private def repo := "https://github.com/libtmux/libtmux-lean.git"

/-- Discard path and checkout overrides that could silently use the developer's local build. -/
private def clean : Array (String × Option String) :=
  #["LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR", "LAKE_HOME", "LEAN_SYSROOT",
    "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"].map (·, none)

/-- Run one step in the consumer's directory and report the failing command and status. -/
private def launch (dir : FilePath) (cmd : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, cwd := some dir, env := clean, stdin := .null }
  let rc ← child.wait
  if rc != 0 then throw (IO.userError s!"{cmd} {args} returned {rc}")

/--
Cross-check the resolved revision against Git and Lake. Reject transitive runtime dependencies.
-/
private def verify (dir : FilePath) (rev : String) : IO Unit := do
  let git := fun args => IO.Process.run {
    cmd := "git", args, cwd := some (dir / ".lake/packages/libtmux"), env := clean }
  unless (← git #["rev-parse", "HEAD"]) == rev ++ "\n" &&
      (← git #["remote", "get-url", "origin"]) == repo ++ "\n" do
    throw (IO.userError "unexpected dependency checkout")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "lake-manifest.json")))
  let #[dep] ← IO.ofExcept ((json.getObjVal? "packages").bind Json.getArr?)
    | throw (IO.userError "expected only the public libtmux dependency")
  for (key, value) in [("type", "git"), ("name", "libtmux"), ("rev", rev), ("url", repo)] do
    unless (← IO.ofExcept ((dep.getObjVal? key).bind Json.getStr?)) == value do
      throw (IO.userError s!"unexpected dependency {key}")
  IO.println s!"Installed libtmux {rev}"

/--
Compile and run a pure application with just the installed dependency. No tmux or supervisor
is needed. Compare bytes with the installed receipt, including the trailing newline.
-/
private def offline (dir : FilePath) : IO Unit := do
  let examples := dir / ".lake/packages/libtmux/Examples"
  IO.FS.writeFile (dir / "Main.lean") (← IO.FS.readFile (examples / "Offline.lean"))
  launch dir "lake" #["--wfail", "build"]
  let reply ← IO.Process.output {
    cmd := ".lake/build/bin/downstream", cwd := some dir, env := clean }
  unless reply.exitCode == 0 && reply.stderr.isEmpty &&
      reply.stdout == (← IO.FS.readFile (examples / "Offline.expected")) do
    throw (IO.userError s!"downstream output mismatch {repr reply.stdout} {reply.stderr}")
  IO.print reply.stdout

/-- Require one complete fence of this language in the supplied section. -/
private def fence (readme language : String) : IO String := do
  let [_, rest] := readme.splitOn ("```" ++ language ++ "\n")
    | throw (IO.userError s!"expected one {language} block")
  let body :: _ :: _ := rest.splitOn "\n```" | throw (IO.userError s!"unclosed {language} block")
  return body ++ "\n"

/--
Replace Main.lean as a reader would. Each program has its own expected output and runs
under a fresh supervisor. The dependency can predate an example added to the README.
-/
private def runReadme (dir : FilePath) (readme : String) : IO Unit := do
  let intro :: sections := readme.splitOn "```lean\n" | throw (IO.userError "missing README")
  if sections.isEmpty || intro.contains "```text\n" then
    throw (IO.userError "expected a Lean program before its output")
  for (part, n) in sections.zipIdx 1 do
    let source ← fence ("```lean\n" ++ part) "lean"
    let expected ← fence part "text"
    IO.println s!"Checking README program {n} of {sections.length}"
    (← IO.getStdout).flush
    IO.FS.writeFile (dir / "Main.lean") source
    IO.FS.writeFile (dir / "Main.expected") expected
    launch dir "lake" #["--wfail", "build"]
    launch "." "lean" #["--run", "scripts/Live.lean", "readme", dir.toString]

/-- Verify that the reader gets one copy of the dependency at an immutable public revision. -/
private def requireGit (rev : String) : String :=
  s!"[[require]]
name = \"libtmux\"
git = \"{repo}\"
rev = \"{rev}\"
"

/-- Only full Git revisions are reproducible across branches and merge strategies. -/
private def checkRev (rev : String) : IO Unit := do
  unless rev.length == 40 && rev.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError "expected a full lowercase SHA")

/-- Install the literal dependency from the README or a supplied candidate revision. -/
private def downstream (root : FilePath) (pin : String) (pureOnly : Bool)
    (readmeOverride : Option String := none) : IO Unit := do
  let readme ← IO.FS.readFile "README.md"
  let isReadme := pin == "--readme"
  let pinned ← do
    let dependency ← fence readme "toml"
    let [_, suffix] := dependency.splitOn "rev = \"" | throw (IO.userError "missing revision")
    let rev := (suffix.dropEnd 2).toString
    checkRev rev
    unless dependency == requireGit rev do throw (IO.userError "unexpected Lake dependency")
    pure rev
  let rev := readmeOverride.getD (if isReadme then pinned else pin)
  checkRev rev
  let dependency := requireGit rev
  IO.FS.writeFile (root / "lean-toolchain") (← IO.FS.readFile "lean-toolchain")
  launch root "lake" #["new", "downstream", "exe"]
  let dir := root / "downstream"
  IO.FS.withFile (dir / "lakefile.toml") .append fun file => do
    file.putStr ("\n" ++ dependency)
  launch dir "lake" #["--wfail", "update"]
  verify dir rev
  if pureOnly then return ← offline dir
  if isReadme then return ← runReadme dir readme
  let source ← IO.FS.readFile (dir / ".lake/packages/libtmux/Examples/Linked.lean")
  IO.FS.writeFile (dir / "Main.lean") ("import Tmux.Proofs\nimport Tmux.Control\n" ++ source ++ "
example (s : Selection Pane) (p : PanePred) :
    s.matching p.normalize = s.matching p :=
  Selection.matching_normalize s p

example {data : Listings} {snap : Snapshot}
    (ok : Snapshot.ofListings data = .ok snap) : snap.WellFormed :=
  (Snapshot.ofListings_spec ok).1

example {p : PaneId} (small : p.value ≤ 4294967295) :
    Id.parse? .pane p.render = some p :=
  Id.parse?_render p small

example {args : Array String} {bytes : ByteArray}
    (ok : Control.encodeLine args = .ok bytes) :
    Control.readLine? args.size bytes.data.toList =
      some (args.toList.map (·.toUTF8.data.toList)) :=
  Control.encodeLine_roundTrip ok
")
  launch dir "lake" #["--wfail", "build"]
  launch "." "lean" #["--run", "scripts/Live.lean", "installed", dir.toString]

/-- Create a clean project, inspect the pin and run its installed examples. -/
def main (args : List String) : IO Unit := do
  let usage :=
    "usage: lean --run scripts/Consumer.lean REVISION [--pure] | --readme [--rev REVISION]"
  let (pin, pureOnly, readmeOverride) ← match args with
    | ["--readme"] => pure ("--readme", false, none)
    | ["--readme", "--rev", rev] => checkRev rev *> pure ("--readme", false, some rev)
    | [rev] => checkRev rev *> pure (rev, false, none)
    | [rev, "--pure"] =>
      if rev == "--readme" then throw (IO.userError usage)
      checkRev rev *> pure (rev, true, none)
    | _ => throw (IO.userError usage)
  IO.FS.withTempDir fun root => downstream root pin pureOnly readmeOverride
