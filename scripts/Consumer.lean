import Lean.Data.Json

/-! Exercise an immutable public Git dependency without access to the checkout's build. -/

open System Lean

private def repo := "https://github.com/libtmux/libtmux-lean.git"

private def clean : Array (String × Option String) :=
  #["LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR", "LAKE_HOME", "LEAN_SYSROOT",
    "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"].map (·, none)

private def launch (dir : FilePath) (cmd : String) (args : Array String) : IO Unit := do
  let child ← IO.Process.spawn { cmd, args, cwd := some dir, env := clean, stdin := .null }
  let rc ← child.wait
  if rc != 0 then throw (IO.userError s!"{cmd} {args} returned {rc}")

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
  IO.FS.writeFile (dir / "Main.lean") ("import Tmux.Proofs\n" ++ source ++ "
example (s : Selection Pane) (p : PanePred) :
    s.matching p.normalize = s.matching p :=
  Selection.matching_normalize s p
")
  launch dir "lake" #["--wfail", "build"]
  launch "." "lean" #["--run", "scripts/Live.lean", "installed", dir.toString]

/-- Create a clean project, inspect the pin and run its installed examples. -/
def main (args : List String) : IO Unit := do
  let [rev] := args | throw (IO.userError "expected the exact Git revision")
  unless rev.length == 40 && rev.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw (IO.userError "expected a full lowercase SHA")
  IO.FS.withTempDir fun root => downstream root rev
