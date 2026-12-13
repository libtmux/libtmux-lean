import Lean
import Tmux
import Tmux.Control
import Tmux.Proofs

/-! Audit the transitive assumptions of the checked library theorems. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut used : Array Name := #[]
  for (name, info) in env.constants do
    if !(info.isTheorem || info.isAxiom) then continue
    let some index := env.getModuleIdxFor? name | continue
    let some modName := env.header.moduleNames[index.toNat]? | continue
    if !(`Tmux).isPrefixOf modName then continue
    if info.isAxiom then throwError "library axiom {name}"
    count := count + 1
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on {axiomName}"
      unless used.contains axiomName do used := used.push axiomName
  if count == 0 then throwError "no library theorems audited"
  logInfo m!"Audited {count} theorem declarations including generated lemmas. Assumptions {used}"

#print axioms Tmux.Selection.matching_normalize
