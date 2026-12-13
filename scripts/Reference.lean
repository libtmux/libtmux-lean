import Lean.Data.Json

/-!
Bind the declarations produced by {lit}`docbuild/Export.lean` to two clean Git checkouts.
Run from the exporter checkout and pass the selected library directory as the last argument.
Use {lit}`--check` to regenerate the artifact in memory and detect even a one-byte difference.
-/

open Lean System

/-- Only the public port supplies reference input, including the supplementary exporter. -/
private def repository := "libtmux/libtmux-lean"

/-- Build inputs, displayed guides, example receipts and the source of capability checks. -/
private def libraryInputs := #[
  "lean-toolchain", "lakefile.toml", "lake-manifest.json", "LICENSE", "README.md", "Tmux.lean",
  "Tmux", "Examples", "docs", "capabilities.json", "scripts/Capabilities.lean",
  "scripts/Documentation.lean", "scripts/tmux-versions.txt"]

/-- Both the compiler query and the file that assembles the result affect artifact identity. -/
private def exporterInputs := #["docbuild/Export.lean", "scripts/Reference.lean"]

/-- Let a failed native tool abort extraction before the output path changes. -/
private def run (dir : FilePath) (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO String := do
  let result ← IO.Process.output { cmd, args, cwd := some dir, env }
  unless result.exitCode == 0 do
    throw (IO.userError s!"{cmd} {args} failed\n{result.stdout}{result.stderr}")
  if !result.stderr.isEmpty then IO.eprint result.stderr
  return result.stdout.trimAscii.toString

/-- A clean source at the supplied immutable revision must be reproducible via Git. -/
private def checkout (root : FilePath) (label : String) : IO String := do
  let git := fun args => run root "git" args
  let remote ← git #["remote", "get-url", "origin"]
  let url := "https://github.com/" ++ repository
  unless remote == url || remote == url ++ ".git" do
    throw (IO.userError s!"{label} must use the public {repository} origin")
  unless (← git #["status", "--porcelain", "--untracked-files=all"]).isEmpty do
    throw (IO.userError s!"{label} has uncommitted changes")
  let rev ← git #["rev-parse", "--verify", "HEAD"]
  if let some expected ← IO.getEnv label then
    unless rev == expected do throw (IO.userError s!"{label} expected {expected}, found {rev}")
  return rev

/-- Hash every selected tracked file in a stable order. Reject absent inputs and odd paths. -/
private def inputs (root : FilePath) (paths : Array String) : IO (Array Json) := do
  let list ← run root "git" (#["ls-files", "--error-unmatch", "--"] ++ paths)
  let files := (list.splitOn "\n").toArray.qsort (· < ·)
  let hashes ← run root "sha256sum" (#["--"] ++ files)
  let lines := (hashes.splitOn "\n").toArray
  unless files.size == lines.size do throw (IO.userError "incomplete SHA-256 file list")
  (files.zip lines).mapM fun (file, line) => do
    let [digest, path] := line.splitOn "  " | throw (IO.userError s!"unknown path {file}")
    unless digest.length == 64 && path == file do throw (IO.userError s!"missing digest {file}")
    return Json.mkObj [("path", toJson file), ("sha256", toJson digest)]

/-- Read a freshly generated JSON document. Never use a prior build after a failed query. -/
private def readJson (file : FilePath) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile file))

/-- Public claims and documented examples must agree with the library before extraction. -/
private def compile (library exporter : FilePath) : IO Json := do
  let lake := fun args => run library "lake" args
  IO.println (← lake #["--wfail", "build", "Tmux", "+Tmux.Control", "Tmux.Proofs"])
  IO.println (← run library "lean" #["--run", "scripts/Documentation.lean"])
  IO.println (← lake #["env", "lean", "-DwarningAsError=true", "--run",
    "scripts/Capabilities.lean", "--check", "capabilities.json"])
  IO.FS.withTempDir fun dir => do
    let out := dir / "symbols.json"
    let tool := (exporter / "docbuild/Export.lean").toString
    let _ ← run library "lake" #["env", "lean", "-DwarningAsError=true", "-Ddoc.verso=true",
      "-Dlinter.missingDocs=true", tool] #[("LIBTMUX_LEAN_DECLARATIONS", some out.toString)]
    readJson out

/-- Refuse a vanished public name, including a renamed constructor used by a refusal claim. -/
private def checkNames (query claims : Json) : Except String Nat := do
  let rows ← (← query.getObjVal? "symbols").getArr?
  let mut names : Std.TreeSet String := {}
  for row in rows do
    let name ← (← row.getObjVal? "name").getStr?
    if names.contains name then throw s!"duplicate public name {name}"
    names := names.insert name
  let mut expected := #["Tmux.Selection.one", "Tmux.Selection.one?", "Tmux.Connection.snapshot",
    "Tmux.Control", "Tmux.Snapshot.ofListings_spec"]
  for group in ["capabilities", "workarounds"] do
    for entry in ← (← claims.getObjVal? group).getArr? do
      for api in ← (← entry.getObjVal? "apis").getArr? do
        expected := expected.push (← api.getStr?)
      if let .ok reason := entry.getObjVal? "error" then
        expected := expected.push (← reason.getStr?)
  let missing := expected.filter (!names.contains ·)
  unless missing.isEmpty do throw s!"unresolved reference names {missing}"
  return names.size

/-- Recheck both Git identities after compiling to reject mixed revisions. -/
private def assemble (library exporter : FilePath) : IO String := do
  let rev ← checkout library "LIBTMUX_DOCS_SOURCE_SHA"
  let producer ← checkout exporter "LIBTMUX_DOCS_LEAN_EXPORTER_SHA"
  let source ← inputs library libraryInputs
  let tooling ← inputs exporter exporterInputs
  let model ← compile library exporter
  let claims ← readJson (library / "capabilities.json")
  let count ← IO.ofExcept (checkNames model claims)
  let bad := claims.compress.replace "Tmux.Error.unsupported" "Tmux.Error.missing"
  if (checkNames model (← IO.ofExcept (Json.parse bad))).isOk then
    throw (IO.userError "audit accepted a missing error constructor")
  unless (← checkout library "LIBTMUX_DOCS_SOURCE_SHA") == rev &&
      (← checkout exporter "LIBTMUX_DOCS_LEAN_EXPORTER_SHA") == producer do
    throw (IO.userError "revision changed during extraction")
  let provenance := Json.mkObj [
    ("files", toJson source),
    ("library", Json.mkObj [("repository", toJson repository), ("revision", toJson rev),
      ("workingTree", toJson false)]),
    ("exporter", Json.mkObj [("repository", toJson repository), ("revision", toJson producer),
      ("files", toJson tooling)])]
  IO.println s!"Extracted {count} names from {rev} with exporter {producer}"
  return (Json.mkObj [
    ("schema", toJson "libtmux-lean-api/1"), ("port", toJson "lean"), ("repo", toJson repository),
    ("revision", toJson rev), ("nativeProvenance", provenance), ("claims", claims),
    ("compiler", ← IO.ofExcept (model.getObjVal? "compiler")),
    ("compilerRevision", ← IO.ofExcept (model.getObjVal? "compilerRevision")),
    ("symbols", ← IO.ofExcept (model.getObjVal? "symbols")),
    ("excluded", ← IO.ofExcept (model.getObjVal? "excluded"))]).compress ++ "\n"

/-- Write the model atomically or compare it with a new compiler run. -/
def main (args : List String) : IO Unit := do
  let check := args.head? == some "--check"
  let roots := if check then args.drop 1 else args
  unless roots.length ≤ 1 do throw (IO.userError "usage: [--check] [library]")
  let exporter ← IO.currentDir
  let library ← IO.FS.realPath (roots.head?.getD ".")
  let bytes ← assemble library exporter
  let dest := library / ".lake/lean-api.json"
  if check then
    unless (← IO.FS.readBinFile dest) == bytes.toUTF8 do
      throw (IO.userError "stale Lean API model")
    IO.println "Reference matches a second extraction"
  else
    let tmp := library / ".lake/lean-api.json.tmp"
    IO.FS.writeFile tmp bytes
    IO.FS.rename tmp dest
    IO.println s!"Wrote {dest}"
