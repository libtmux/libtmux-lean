module

public import Tmux.Query.Predicate

/-! Local predicate simplification preserves the truth value on each observed row. -/

public section
namespace Tmux

/-- Cancelling an existing negation still inverts the result. -/
theorem Pred.eval_invert {Row Atom : Type} [Matches Row Atom]
    (s : Snapshot) (row : Row) (p : Pred Atom) :
    p.invert.eval s row = !(p.eval s row) := by
  cases p <;> simp [Pred.invert, Pred.eval]

/-- Normalization never changes the truth value of a local predicate. -/
theorem Pred.eval_normalize {Row Atom : Type} [Matches Row Atom]
    (s : Snapshot) (row : Row) (p : Pred Atom) :
    p.normalize.eval s row = p.eval s row := by
  induction p <;> simp [Pred.normalize, Pred.eval, Pred.eval_invert, *]

/-- Both the rows in order and the shared observation survive normalization. -/
theorem Selection.matching_normalize {Row Atom : Type} [Matches Row Atom]
    (s : Selection Row) (p : Pred Atom) :
    s.matching p.normalize = s.matching p := by
  simp [Selection.matching, Pred.eval_normalize]

/-- Normalizing any typed query preserves exact selection results on a captured snapshot. -/
theorem Query.evaluate_normalize {α : Type} (q : Query α) (s : Snapshot) :
    q.normalize.evaluate s = q.evaluate s := by
  cases q <;> exact Selection.matching_normalize _ _

end Tmux
