/-! Run the offline gates from the package root with the pinned toolchain. -/

open System

private def run (cmd : String) (args : Array String) (input : Option String := none)
    (failure : Option String := none) : IO Unit := do
  let result ← IO.Process.output { cmd, args } input
  let output := result.stdout ++ result.stderr
  if let some expected := failure then
    unless result.exitCode != 0 && output.contains expected do
      throw (IO.userError s!"expected failure containing {expected}\n{output}")
    IO.println s!"Confirmed failure with {expected}"
  else
    IO.print output
    if result.exitCode != 0 then
      throw (IO.userError s!"{cmd} {args} exited with {result.exitCode}")

private def lake (args : Array String) : IO Unit := run "lake" args

private def diagnostic (input message : String) : IO Unit :=
  run "lake" #["env", "lean", "--stdin", "-Dlinter.missingDocs=true", "-DwarningAsError=true"]
    (some input) (some message)

private def checkPins : IO Unit := do
  unless (← IO.Process.run { cmd := "readlink", args := #["CLAUDE.md"] }) == "AGENTS.md\n" &&
      (← FilePath.pathExists "CLAUDE.md") do
    throw (IO.userError "expected CLAUDE.md to link to AGENTS.md")
  let [line] := ((← IO.FS.readFile ".tool-versions").splitOn "\n").filter (·.startsWith "lean ")
    | throw (IO.userError "missing Lean version in .tool-versions")
  let version := (line.drop 5).trimAscii.toString
  let toolchain ← IO.FS.readFile "lean-toolchain"
  unless !version.isEmpty && toolchain == s!"leanprover/lean4:v{version}\n" do
    throw (IO.userError "toolchain pins differ")

private def sources (root : FilePath) : IO (Array String) := do
  let paths ← root.walkDir
  return ((paths.filter (·.extension == some "lean")).map (·.toString)).qsort (· < ·)

private def checkLibrary : IO Unit := do
  lake #["env", "lean", "--version"]
  lake #["--wfail", "update"]
  run "git" #["diff", "--exit-code", "--", "lake-manifest.json", "lean-toolchain"]
  lake #["check-build"]
  lake #["--wfail", "build"]
  let modules := #["Tmux"] ++ (← sources "Tmux").map fun file =>
    (file.dropEnd 5).toString.replace "/" "."
  lake (#["--wfail", "build"] ++ modules.map ("+" ++ ·) ++ #["tmuxTests"])
  lake #["--wfail", "shake", "--keep-public"]
  let lint := #["--wfail", "lint", "--builtin-only", "--linters=.missingDocs"]
  lake lint
  lake (lint ++ modules)
  lake #["check-test"]
  lake #["--wfail", "test"]

private def checkFailures : IO Unit := do
  run "lake" #["test", "--", "fail"] none (some "assertion failed: deliberate failure")
  diagnostic "module\npublic import Tmux.Pure\npublic def undocumented : Nat := 42\n"
    "missing doc string for public def undocumented"
  diagnostic "import Tmux.Pure\nexample (w : Tmux.WindowId) : Tmux.PaneId := w\n" "Type mismatch"
  diagnostic "import Tmux.Pure\n#check Tmux.PanePred.textPrefix Tmux.PaneField.width \"100\"\n"
    "Application type mismatch"

private def checkClaims : IO Unit := do
  lake #["env", "lean", "-DwarningAsError=true", "scripts/Axioms.lean"]
  let verify := #["env", "lean", "--run", "scripts/Capabilities.lean", "--check"]
  lake (verify.push "capabilities.json")
  IO.FS.withTempDir fun dir => do
    let changed := dir / "stale.json"
    let claims ← IO.FS.readFile "capabilities.json"
    IO.FS.writeFile changed (claims.replace "\"handling\": \"refuse\"" "\"handling\": \"repair\"")
    run "lake" (verify.push changed.toString) none (some "capabilities differ")
  run "lean" #["--run", "scripts/RemoveGuards.lean"]

/-- Check the entire package, including skipped imports and expected diagnostics. -/
def main : IO Unit := do
  checkPins
  checkLibrary
  checkFailures
  checkClaims
  run "lake" #["env", "lean", "--stdin", "-DwarningAsError=true"]
    (some "import Tmux\n#check Tmux.Connection\n")
  for file in ← sources "Examples" do
    lake #["env", "lean", "-DwarningAsError=true", file]
  for file in ← sources "scripts" do
    let linked := #["scripts/Axioms.lean", "scripts/Guards.lean", "scripts/Capabilities.lean"]
    if !linked.contains file then
      run "lean" #["-DwarningAsError=true", file]
  run "git" #["diff", "--check"]
