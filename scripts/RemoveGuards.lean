import Lean.Data.Json

/-! Check every refusal witness against a disposable copy with the guards removed.
The copy can only build the pure classifier. It has no client or live transport. -/

open System Lean

/-- Replace one guard body in the scratch checkout. Abort on source drift or an ambiguous match. -/
private def disable (file : FilePath) (declaration stop args : String) : IO Unit := do
  let source ← IO.FS.readFile file
  let failed := IO.userError s!"review guard mutation in {file}"
  let [before, rest] := source.splitOn declaration | throw failed
  let [body, after] := rest.splitOn stop | throw failed
  let header :: _ :: _ := body.splitOn ":= do" | throw failed
  let bypass := s!":= do\n  let _ := {args}\n  return ()\n\n"
  IO.FS.writeFile file (before ++ declaration ++ header ++ bypass ++ stop ++ after)

/-- Build and execute the classifier with the scratch project's own dependencies. -/
private def runLake (dir : FilePath) (args : Array String) (exitCode : UInt32 := 0) :
    IO String := do
  let out ← IO.Process.output {
    cmd := "lake", args, cwd := some dir
    env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)] }
  if out.exitCode != exitCode then
    throw (IO.userError s!"Lake exited with {out.exitCode}\n{out.stdout}\n{out.stderr}")
  return out.stdout

/-- Read the published IDs independently so dropping a negative test also fails the audit. -/
private def witnesses : IO (Array String) := do
  let data ← IO.ofExcept (Json.parse (← IO.FS.readFile "capabilities.json"))
  let mut names := #["floor"]
  for kind in ["capabilities", "workarounds"] do
    let items ← IO.ofExcept ((data.getObjVal? kind).bind Json.getArr?)
    for item in items do
      names := names.push (← IO.ofExcept ((item.getObjVal? "id").bind Json.getStr?))
  return names

/-- Verify all original guards, then require a specific failure for each removed one. -/
def main : IO Unit := do
  let args := #["env", "lean", "--run", "scripts/Guards.lean"]
  IO.print (← runLake "." args)
  let expected ← witnesses
  IO.FS.withTempDir fun root => do
    for dir in ["Tmux/Support", "Tmux/Protocol", "scripts"] do IO.FS.createDirAll (root / dir)
    for file in ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Tmux/Error.lean",
        "Tmux/Model.lean", "Tmux/Layout.lean", "Tmux/Protocol/Json.lean",
        "Tmux/Support.lean", "Tmux/Support/Native.lean", "Tmux/Support/Versions.lean",
        "scripts/Guards.lean"] do
      IO.FS.writeBinFile (root / file) (← IO.FS.readBinFile file)
    disable (root / "Tmux/Support/Versions.lean") "def qualify " "end Version" "v"
    disable (root / "Tmux/Support.lean") "def avoid " "end Internal" "(v, defect)"
    disable (root / "Tmux/Support.lean") "def Version.require " "end Tmux" "(v, cap)"
    let _ ← runLake root #["--wfail", "build", "+Tmux.Support.Native"]
    let output ← runLake root args 1
    let lines := output.splitOn "\n"
    unless expected.all (fun id => lines.contains ("UNGUARDED " ++ id)) &&
        (lines.filter (·.startsWith "UNGUARDED ")).length == expected.size do
      throw (IO.userError s!"unexpected guard failures\n{output}")
    IO.println s!"Removing guards made all {expected.size} negative cases fail"
