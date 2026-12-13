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
    -- Include local Tmux declarations so the negative check can inject an untrusted proof.
    if let some index := env.getModuleIdxFor? name then
      let some modName := env.header.moduleNames[index.toNat]? | continue
      if !(`Tmux).isPrefixOf modName then continue
    else if !(`Tmux).isPrefixOf name then continue
    if info.isAxiom then throwError "library axiom {name}"
    count := count + 1
    for axiomName in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on {axiomName}"
      unless used.contains axiomName do used := used.push axiomName
  if count == 0 then throwError "no library theorems audited"
  logInfo m!"Audited {count} theorem declarations including generated lemmas. Assumptions {used}"

#print axioms Tmux.Id.kind_of_parse?
#print axioms Tmux.Protocol.feed_chunks
#print axioms Tmux.Format.decode_panes
#print axioms Tmux.Snapshot.ofListings_spec
#print axioms Tmux.Selection.one_eq_ok_iff
#print axioms Tmux.Selection.matching_normalize
#print axioms Tmux.Command.argv_roundTrip
#print axioms Tmux.Control.encodeLine_roundTrip
#print axioms Tmux.Layout.wellFormed_of_parse
