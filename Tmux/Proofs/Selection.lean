module

public import Tmux.Query.Predicate

/-! Membership, order and cardinality refer to one already acquired observation.
An arbitrary projection to values can still contain repeated values. -/

public section
namespace Tmux.Selection

variable {α : Type} (s : Selection α)

/-- Filtering preserves the parent observation used by relation predicates. -/
theorem filter_snapshot (p : α → Bool) : (s.filter p).snapshot = s.snapshot := rfl

/-- Mapping preserves the parent observation used by relation predicates. -/
theorem map_snapshot {β : Type} (f : α → β) : (s.map f).snapshot = s.snapshot := rfl

/-- Membership in a mapped selection matches mapped membership in its array. -/
theorem mem_map {β : Type} (f : α → β) (b : β) :
    b ∈ s.map f ↔ ∃ a ∈ s, f a = b := by
  change b ∈ s.toArray.map f ↔ ∃ a ∈ s.toArray, f a = b
  exact Array.mem_map

/-- Membership after filtering requires both an observed row and a true predicate. -/
theorem mem_filter (p : α → Bool) (row : α) :
    row ∈ (s.filter p).toArray ↔ row ∈ s.toArray ∧ p row = true :=
  Array.mem_filter

/-- Repeated filtering preserves the input order of rows passing both tests. -/
theorem filter_filter (p q : α → Bool) :
    (s.filter p).filter q = s.filter fun a => p a && q a := by
  simp [filter, Array.filter_filter, Bool.and_comm]

/-- The matching API tests its closed expression against the same snapshot as the selection. -/
theorem mem_matching (panes : Selection Pane) (p : PanePred) (row : Pane) :
    row ∈ (panes.matching p).toArray ↔ row ∈ panes.toArray ∧ p.eval panes.snapshot row = true :=
  mem_filter panes (fun r => p.eval panes.snapshot r) row

/-- A successful exact lookup determines the entire selected array, and conversely. -/
theorem one_eq_ok_iff (a : α) : s.one = .ok a ↔ s.toArray = #[a] := by
  constructor
  · intro ok
    unfold one at ok
    split at ok
    · rename_i single
      obtain ⟨b, hb⟩ := Array.size_eq_one_iff.mp single
      simp [hb] at ok
      simp [hb, ok]
    · split at ok <;> contradiction
  · intro h
    simp [one, h]

/-- The optional variant returns a value in exactly the same singleton case. -/
theorem one?_eq_some_iff (a : α) : s.one? = .ok (some a) ↔ s.toArray = #[a] := by
  rw [← one_eq_ok_iff]
  unfold one?
  cases s.one with
  | ok row => simp
  | error why => cases why <;> simp

/-- Absence is successful only for the empty array. Ambiguity remains an error. -/
theorem one?_eq_none_iff : s.one? = .ok Option.none ↔ s.toArray = #[] := by
  by_cases h : s.toArray.size = 0
  · simp [one?, one, Array.size_eq_zero_iff.mp h]
  · have hn := mt Array.size_eq_zero_iff.mpr h
    by_cases single : s.toArray.size = 1
    · simp [one?, one, single, hn]
    · simp [one?, one, single, h, hn]

end Tmux.Selection
