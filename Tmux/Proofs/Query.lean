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

/-- Cancelling an existing session negation still inverts the result. -/
theorem SessionPred.eval_invert (s : Snapshot) (row : Session) (p : SessionPred) :
    p.invert.eval s row = !(p.eval s row) := by
  cases p <;> simp [SessionPred.invert, SessionPred.eval]

/-- Normalization preserves local session predicate truth values. -/
theorem SessionPred.eval_normalize (s : Snapshot) (row : Session) (p : SessionPred) :
    p.normalize.eval s row = p.eval s row := by
  induction p <;> simp [SessionPred.normalize, SessionPred.eval, SessionPred.eval_invert, *]

/-- Filtering sessions by a normalized predicate produces the same selection. -/
theorem Selection.matchingSessions_normalize (s : Selection Session) (p : SessionPred) :
    s.matchingSessions p.normalize = s.matchingSessions p := by
  simp [Selection.matchingSessions, SessionPred.eval_normalize]

/-- Cancelling an existing window negation still inverts the result. -/
theorem WindowPred.eval_invert (s : Snapshot) (row : Window) (p : WindowPred) :
    p.invert.eval s row = !(p.eval s row) := by
  cases p <;> simp [WindowPred.invert, WindowPred.eval]

/-- Normalization preserves local window predicate truth values. -/
theorem WindowPred.eval_normalize (s : Snapshot) (row : Window) (p : WindowPred) :
    p.normalize.eval s row = p.eval s row := by
  induction p <;> simp [WindowPred.normalize, WindowPred.eval, WindowPred.eval_invert, *]

/-- Filtering windows by a normalized predicate produces the same selection. -/
theorem Selection.matchingWindows_normalize (s : Selection Window) (p : WindowPred) :
    s.matchingWindows p.normalize = s.matchingWindows p := by
  simp [Selection.matchingWindows, WindowPred.eval_normalize]

/-- Cancelling an existing client negation still inverts the result. -/
theorem ClientPred.eval_invert (s : Snapshot) (row : AttachedClient) (p : ClientPred) :
    p.invert.eval s row = !(p.eval s row) := by
  cases p <;> simp [ClientPred.invert, ClientPred.eval]

/-- Normalization preserves local client predicate truth values. -/
theorem ClientPred.eval_normalize (s : Snapshot) (row : AttachedClient) (p : ClientPred) :
    p.normalize.eval s row = p.eval s row := by
  induction p <;> simp [ClientPred.normalize, ClientPred.eval, ClientPred.eval_invert, *]

/-- Filtering clients by a normalized predicate produces the same selection. -/
theorem Selection.matchingClients_normalize (s : Selection AttachedClient) (p : ClientPred) :
    s.matchingClients p.normalize = s.matchingClients p := by
  simp [Selection.matchingClients, ClientPred.eval_normalize]

/-- Normalizing any typed query preserves exact selection results on a captured snapshot. -/
theorem Query.evaluate_normalize {α : Type} (q : Query α) (s : Snapshot) :
    q.normalize.evaluate s = q.evaluate s := by
  cases q with
  | panes p => exact Selection.matching_normalize s.panes p
  | sessions p => exact Selection.matchingSessions_normalize s.sessions p
  | windows p => exact Selection.matchingWindows_normalize s.windows p
  | clients p => exact Selection.matchingClients_normalize s.attachedClients p

end Tmux
