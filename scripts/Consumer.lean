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
Build an executable and an external theorem from the installed code, then run isolated examples.
-/
private def downstream (root : FilePath) (rev : String) : IO Unit := do
  IO.FS.writeFile (root / "lean-toolchain") (← IO.FS.readFile "lean-toolchain")
  launch root "lake" #["new", "downstream", "exe"]
  let dir := root / "downstream"
  IO.FS.withFile (dir / "lakefile.toml") .append fun file => do
    file.putStrLn s!"
[[require]]
name = \"libtmux\"
git = \"{repo}\"
rev = \"{rev}\""
  launch dir "lake" #["--wfail", "update"]
  verify dir rev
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
  let [rev] := args | throw (IO.userError "expected the exact Git revision")
  unless rev.length == 40 && rev.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError "expected a full lowercase SHA")
  IO.FS.withTempDir fun root => downstream root rev
