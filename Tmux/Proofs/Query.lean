module

public import Tmux.Query.Predicate

/-! Local predicate simplification preserves the truth value on each observed row. -/

public section
namespace Tmux

/-- Cancelling an existing negation still inverts the result. -/
theorem PanePred.eval_invert (s : Snapshot) (row : Pane) (p : PanePred) :
    p.invert.eval s row = !(p.eval s row) := by
  cases p <;> simp [PanePred.invert, PanePred.eval]

/-- Normalization never changes the truth value of a local pane criterion. -/
theorem PanePred.eval_normalize (s : Snapshot) (row : Pane) (p : PanePred) :
    p.normalize.eval s row = p.eval s row := by
  induction p <;> simp [PanePred.normalize, PanePred.eval, PanePred.eval_invert, *]

/-- Both the rows in order and the shared observation survive normalization. -/
theorem Selection.matching_normalize (s : Selection Pane) (p : PanePred) :
    s.matching p.normalize = s.matching p := by
  simp [Selection.matching, PanePred.eval_normalize]

end Tmux
