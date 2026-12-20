/-! Run the offline gates from the package root with the pinned toolchain. -/

open System

/-- Match a negative check by both status and diagnostic. A broken import must fail the suite. -/
private def run (cmd : String) (args : Array String) (input : Option String := none)
    (failure : Option String := none) : IO Unit := do
  IO.println s!"Running {cmd} {String.intercalate " " args.toList}"
  (← IO.getStdout).flush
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

/-- Run a successful Lake command from the current checkout with its pinned toolchain. -/
private def lake (args : Array String) : IO Unit := run "lake" args

/-- Elaborate a deliberately invalid client on stdin and verify why Lean rejected it. -/
private def diagnostic (input message : String) : IO Unit :=
  run "lake" #["env", "lean", "--stdin", "-Ddoc.verso=true",
      "-Dlinter.missingDocs=true", "-DwarningAsError=true"]
    (some input) (some message)

/-!
The caller uses one line per reusable workflow. Compare those two references and the
maintainer's links together, before anyone builds against a different site checkout.
The shared workflow still checks the artifact and source identities at runtime.
-/

/-- Read the two unquoted GitHub Actions references in the repository's workflow format. -/
private def siteRevision (workflow : String) : Except String String := do
  let start := "uses: libtmux/docs/.github/workflows/"
  let calls := (workflow.splitOn "\n").map (·.trimAscii.toString) |>.filter (·.startsWith start)
  let [build, publish] := calls | throw "expected two reusable docs workflows"
  let [_, rev] := build.splitOn "@" | throw "missing docs revision"
  unless rev.length == 40 && rev.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "expected a full docs commit"
  unless build == start ++ "port-docs.yml@" ++ rev &&
      publish == start ++ "reusable-deploy.yml@" ++ rev do
    throw "docs build and deployment pins differ"
  return rev

/-- Reject a moving branch, mismatched calls and links to an older set of site instructions. -/
private def checkSite : IO Unit := do
  let workflow ← IO.FS.readFile ".github/workflows/docs.yml"
  let rev ← IO.ofExcept (siteRevision workflow)
  let other := if rev.startsWith "0" then "1" else "0"
  let changed := other ++ (rev.drop 1).toString
  let mismatch := workflow.replace ("port-docs.yml@" ++ rev) ("port-docs.yml@" ++ changed)
  if (siteRevision mismatch).isOk || (siteRevision (workflow.replace rev "main")).isOk then
    throw (IO.userError "invalid site pins passed")
  let guide ← IO.FS.readFile "docs/libtmux.org.md"
  let targets := (guide.splitOn "https://github.com/libtmux/docs/blob/").drop 1
  unless !targets.isEmpty && targets.all (·.startsWith (rev ++ "/")) do
    throw (IO.userError s!"update the shared site links in docs/libtmux.org.md to {rev}")
  IO.println s!"Checked the builder, publisher and site guide at {rev}"

/--
Fail before changing dependencies if either toolchain pin or the relative agent link differs.
-/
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
  checkSite

/--
Sort all Lean sources beneath a root so optional modules cannot vanish behind the default import.
-/
private def sources (root : FilePath) : IO (Array String) := do
  let paths ← root.walkDir
  return ((paths.filter (·.extension == some "lean")).map (·.toString)).qsort (· < ·)

/--
Regenerate the manifest, build all modules, check imports, lint and execute the offline driver.
-/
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
  -- Lake 4.37 loads a fresh environment per named module. Limit how many stay resident.
  let batch := 4
  for start in [:modules.size:batch] do
    lake (lint ++ modules.extract start (start + batch))
  lake #["check-test"]
  lake #["--wfail", "test"]

/-- Prove that failing assertions and erroneous public examples actually break the build. -/
private def checkFailures : IO Unit := do
  run "lake" #["test", "--", "fail"] none (some "assertion failed: deliberate failure")
  diagnostic "module\npublic import Tmux.Pure\npublic def undocumented : Nat := 42\n"
    "missing doc string for public def undocumented"
  diagnostic "import Tmux.Pure\n/-- See {name}`Tmux.Selection.nonexistent`. -/\ndef bad := 1\n"
    "Unknown constant `Tmux.Selection.nonexistent`"
  diagnostic "import Tmux.Pure\nexample (w : Tmux.WindowId) : Tmux.PaneId := w\n" "Type mismatch"
  diagnostic "import Tmux.Pure\n#check Tmux.PanePred.textPrefix Tmux.PaneField.width \"100\"\n"
    "Application type mismatch"
  diagnostic ("import Tmux\nimport Tmux.Control\n" ++
    "example (c : Tmux.Control .snapshots) : Tmux.TmuxIO Tmux.Control.Output := c.nextOutput\n")
    "Application type mismatch"

/--
Audit theorems and manifest bytes, then detect drift and missing guards on disposable copies.
-/
private def checkClaims : IO Unit := do
  lake #["env", "lean", "-Ddoc.verso=true", "-DwarningAsError=true", "scripts/Axioms.lean"]
  -- Check the audit itself, even when the compiler accepts a proof with a warning.
  let audit ← IO.FS.readFile "scripts/Axioms.lean"
  let changed := audit.replace "run_cmd do" "theorem Tmux.admitted : True := by sorry\nrun_cmd do"
  run "lake" #["env", "lean", "--stdin"] (some changed) (some "Tmux.admitted depends on sorryAx")
  let verify := #["env", "lean", "-Ddoc.verso=true", "-DwarningAsError=true", "--run",
    "scripts/Capabilities.lean", "--check"]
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
  let checked := #["-Ddoc.verso=true", "-DwarningAsError=true"]
  run "lean" (checked ++ #["--run", "scripts/Documentation.lean"])
  checkLibrary
  checkFailures
  checkClaims
  run "lake" #["env", "lean", "--stdin", "-DwarningAsError=true"]
    (some "import Tmux\n#check Tmux.Connection\n")
  for file in ← sources "docbuild" do
    lake (#["env", "lean"] ++ checked ++ #[file])
  for file in ← sources "Examples" do
    lake (#["env", "lean"] ++ checked ++ #[file])
  for file in ← sources "scripts" do
    let audited := #["scripts/Axioms.lean", "scripts/Capabilities.lean",
      "scripts/Documentation.lean"]
    if ["scripts/Guards.lean", "scripts/Compare.lean", "scripts/Stress.lean",
        "scripts/Benchmark.lean"].contains file then
      lake (#["env", "lean"] ++ checked ++ #[file])
    else if !audited.contains file then run "lean" (checked.push file)
  run "git" #["diff", "--check"]
