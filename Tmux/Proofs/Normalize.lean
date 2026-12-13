module

public import Tmux.Model

/-! The ordered array and identity map in one normalized table agree on every key.
The proof uses the same insertion and array fold as snapshot construction. -/

namespace Tmux.Internal.Table

variable {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] [BEq α]
  {key : α → κ} {t t' : Table κ α} {keys : List κ}

/-- The observed prefix determines row order, uniqueness and index coverage together. -/
private def Valid (key : α → κ) (keys : List κ) (t : Table κ α) : Prop :=
  t.rows.toList.map key = keys.eraseDups ∧ (t.rows.toList.map key).Nodup ∧
    ∀ k, t.index[k]?.isSome = true ↔ k ∈ keys

/-- Appending a new key keeps it at the end. An existing one retains its original position. -/
private theorem valid_add (row : α) (before : Valid key keys t)
    (ok : t.add (key row) row = .ok t') : Valid key (keys ++ [key row]) t' := by
  obtain ⟨order, distinct, covered⟩ := before
  have seen := covered (key row)
  unfold add at ok
  cases lookup : t.index[key row]? with
  | some previous =>
    simp [lookup] at seen ok
    split at ok <;> simp at ok
    subst t'
    refine ⟨?_, distinct, fun k => ?_⟩
    · rw [List.eraseDups_append]
      simp [List.removeAll, seen, order]
    · rw [covered]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨Or.inl, fun h => h.elim id (fun eq => eq.symm ▸ seen)⟩
  | none =>
    simp [lookup] at seen ok
    subst t'
    refine ⟨?_, ?_, fun k => ?_⟩
    · rw [List.eraseDups_append]
      simp [List.removeAll, seen, order, List.eraseDups_cons]
    · simp [List.nodup_append, distinct]
      intro a ha eq
      apply seen
      rw [← List.mem_eraseDups, ← order]
      exact List.mem_map.mpr ⟨a, by simpa using ha, eq⟩
    · by_cases eq : key row = k
      · subst k
        simp
      · rw [Std.HashMap.getElem?_insert, ite_eq_right (mt beq_iff_eq.mp eq)]
        simpa [Ne.symm eq] using covered k

/-- Thread the prefix invariant through the remaining rows, stopping on a conflict. -/
private theorem valid_fold (rest : List α) (before : Valid key keys t)
    (ok : rest.foldlM (fun tbl r => tbl.add (key r) r) t = Except.ok t') :
    Valid key (keys ++ rest.map key) t' := by
  induction rest generalizing t keys with
  | nil =>
    change Except.ok t = Except.ok t' at ok
    cases ok
    simpa using before
  | cons row tail ih =>
    rw [List.foldlM_cons] at ok
    cases result : t.add (key row) row with
    | error e => rw [result] at ok; contradiction
    | ok next =>
      rw [result] at ok
      simpa using ih (valid_add row before result) ok

/--
Successful normalization keeps the first occurrence order, publishes no duplicate identity
and indexes every input key. A conflicting duplicate can instead fail the whole observation.
-/
public theorem normalize_spec {rows : Array α} (ok : normalize key rows = .ok t) :
    t.rows.toList.map key = (rows.toList.map key).eraseDups ∧
    (t.rows.toList.map key).Nodup ∧
    ∀ k, t.index[k]?.isSome = true ↔ k ∈ rows.toList.map key := by
  have empty : Valid key [] ({} : Table κ α) := by
    simp [Valid]
  unfold normalize at ok
  rw [← Array.foldlM_toList] at ok
  have result := valid_fold rows.toList empty ok
  simpa [Valid] using result

end Tmux.Internal.Table
