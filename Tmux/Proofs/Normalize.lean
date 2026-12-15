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

namespace Tmux.Internal

/-- Folding rows into buckets maintains exact key-filtered membership. -/
private theorem groupBy_fold {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    [LawfulHashable κ] (key : α → Option κ) (rest : List α)
    (map : Std.HashMap κ (Array α)) (seen : List α)
    (inv : ∀ k a, a ∈ map.getD k #[] ↔ a ∈ seen ∧ key a = some k) :
    ∀ k a, a ∈ (rest.foldl (fun m row =>
      match key row with
      | some k => m.insert k ((m.getD k #[]).push row)
      | none => m) map).getD k #[] ↔ (a ∈ seen ∨ a ∈ rest) ∧ key a = some k := by
  induction rest generalizing map seen with
  | nil =>
    intro k a
    simpa using inv k a
  | cons row tail ih =>
    intro k a
    simp only [List.foldl_cons]
    have step : ∀ k' b, b ∈ (match key row with
        | some j => map.insert j ((map.getD j #[]).push row)
        | none => map).getD k' #[] ↔ (b ∈ seen ∨ b = row) ∧ key b = some k' := by
      intro k' b
      cases hk : key row with
      | none =>
        rw [inv]
        constructor
        · rintro ⟨hb, eq⟩; exact ⟨Or.inl hb, eq⟩
        · rintro ⟨hb | rfl, eq⟩
          · exact ⟨hb, eq⟩
          · rw [hk] at eq; contradiction
      | some j =>
        rw [Std.HashMap.getD_insert]
        by_cases eq : j == k'
        · have jk : j = k' := beq_iff_eq.mp eq
          subst k'
          simp only [eq, ↓reduceIte, Array.mem_push, inv]
          constructor
          · rintro (⟨hb, eq'⟩ | rfl)
            · exact ⟨Or.inl hb, eq'⟩
            · exact ⟨Or.inr rfl, hk⟩
          · rintro ⟨hb | rfl, eq'⟩
            · exact Or.inl ⟨hb, eq'⟩
            · exact Or.inr rfl
        · simp only [eq, Bool.false_eq_true, ↓reduceIte, inv]
          constructor
          · rintro ⟨hb, eq'⟩; exact ⟨Or.inl hb, eq'⟩
          · rintro ⟨hb | rfl, eq'⟩
            · exact ⟨hb, eq'⟩
            · rw [hk] at eq'
              cases eq'
              exact absurd (beq_iff_eq.mpr rfl) eq
    have := ih _ (row :: seen) (fun k' b => by
      simpa [List.mem_cons, or_comm] using step k' b) k a
    simpa [List.mem_cons, or_assoc, or_left_comm, or_comm] using this

/-- Every reverse-index bucket contains exactly the input rows matching that key. -/
public theorem groupBy_spec {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    [LawfulHashable κ] (key : α → Option κ) (rows : Array α) (k : κ) (a : α) :
    a ∈ (groupBy key rows).getD k #[] ↔ a ∈ rows ∧ key a = some k := by
  unfold groupBy
  rw [← Array.foldl_toList]
  have h := groupBy_fold key rows.toList ({} : Std.HashMap κ (Array α)) []
    (fun k' b => by simp) k a
  exact h.trans (by simp)

end Tmux.Internal
