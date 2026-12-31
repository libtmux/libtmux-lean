import Tmux.Support.Native

/-! Independent negative cases. Run these checks both normally and in a copy with
the protection removed. No command in this file is submitted to a daemon. -/

open Tmux Tmux.Internal

/-- Exercises the alias and flag parser in {name}`Native.prepare`. -/
private def literal (v : Version) (words : Array String) : Except Error Unit :=
  (Native.prepare v words true).map (fun _ => ())

/--
Pair each shared rule with an independent, deliberately ineligible request. Keep the server
offline.
-/
private def cases : List (String × Except Error Unit) := [
  ("floor", literal (.stable 3) #["new", "-d"]),
  ("control-mode", Version.require (.stable 3) .control),
  ("control-pane-off", Version.require (.stable 6) .controlPaneOff),
  ("buffer-delete-named", literal .minimum #["delete-b", "-bmissing"]),
  ("buffer-rename", literal .minimum #["setb", "-bmissing", "-n", "next"]),
  ("layout-without-checksum", literal .minimum #["selectl", "-t@0", "80x24,0,0,0"]),
  ("layout-json", literal ⟨3, 7, .stable (some 'c')⟩ #["selectl", "-t@0", "{}"]),
  ("layout-mirrored-main", literal (.stable 4) #["selectl", "-t@0", "main-horizontal-mirrored"]),
  ("capture-trim-blank-cells", literal .minimum #["capturep", "-pNt%0", "-T"]),
  ("capture-line-flags", literal (.stable 6) #["capture-p", "-pFt%0"]),
  ("list-keys-format", literal (.stable 6) #["lsk", "-F#{key_string}"]),
  ("pane-border-style-per-pane",
    literal (.stable 6) #["set", "-pt%0", "pane-border-style", "fg=red"]),
  ("program-argv", Version.require (.stable 3) .programArgv),
  ("program-owned", Version.require (.stable 3) .programOwned),
  ("run-shell-output-in-copy-mode", avoid .minimum .jobOutput),
  ("break-pane-misnames-windows", literal (.stable 7) #["breakp", "-ds%0"]),
  ("split-window-percent-size", literal (.stable 4) #["splitw", "-dhp40"]),
  ("name-separators-rejected", literal (.stable 7) #["neww", "-dn", "x:y"])]

/-- Rules whose first release is the floor. Only the floor check can refuse them. -/
private def floorLevel : List String := ["floor", "control-mode", "program-argv", "program-owned"]

/-- Exit nonzero and enumerate every missing guard. -/
def main : IO UInt32 := do
  let mut failed := false
  for (name, result) in cases do
    let refused := match result with
      | .error (.unsupported feature _) => feature.id == name
      | .error (.unsupportedVersion _) => floorLevel.contains name
      | _ => false
    if !refused then
      IO.println ("UNGUARDED " ++ name)
      failed := true
  if failed then return 1
  IO.println s!"Verified {cases.length} refusal boundaries"
  return 0
