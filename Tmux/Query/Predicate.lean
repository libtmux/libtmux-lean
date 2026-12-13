module

public import Tmux.Model

/-! Local predicates over the complete graph. Each relation states its unit of observation. -/

public section
namespace Tmux

/-- A pane field indexed by the type a comparison must accept. -/
inductive PaneField : Type → Type where
  /-- Exact Unicode title. -/
  | title : PaneField String
  /-- Columns. -/
  | width : PaneField Nat
  /-- Rows. -/
  | height : PaneField Nat
  /-- Current pane of this window. -/
  | active : PaneField Bool
  /-- Exited pane retained by tmux. -/
  | dead : PaneField Bool

/-- Read a field with no dynamic conversion. -/
@[expose] def PaneField.read {α : Type} (f : PaneField α) (p : Pane) : α :=
  match f with
  | .title => p.title
  | .width => p.width
  | .height => p.height
  | .active => p.active
  | .dead => p.dead

/-- Stable token used in saved criteria. -/
def PaneField.token {α : Type} (f : PaneField α) : String :=
  match f with
  | .title => "title"
  | .width => "width"
  | .height => "height"
  | .active => "active"
  | .dead => "dead"

/-- Quantification over a complete, possibly empty, relationship. -/
inductive Quantifier where
  /-- At least one row matches. -/
  | some
  /-- All rows match, including on an empty relation. -/
  | every
  /-- No rows match, including on an empty relation. -/
  | none
deriving Repr, DecidableEq

/-- Interpret a quantifier without consulting a live server. -/
def Quantifier.test (q : Quantifier) (rows : Selection α) (p : α → Bool) : Bool :=
  match q with
  | .some => rows.any p
  | .every => rows.all p
  | .none => rows.none p

/-- Resolve a client's optional session in a complete observation. -/
def Snapshot.sessionFor? (s : Snapshot) (client : AttachedClient) : Option Session := do
  let id ← client.sessionId
  s.sessions.toArray.find? (·.id == id)

/-- Clients attached to any session that contains this pane, once per client. -/
def Snapshot.clientsFor (s : Snapshot) (pane : PaneId) : Selection AttachedClient :=
  let sessions := s.sessionsContaining pane
  s.attachedClients.filter fun client =>
    client.sessionId.any fun id => sessions.any (·.id == id)

/-- Inspectable criteria for a physical pane. All text comparisons are case sensitive. -/
inductive PanePred where
  /-- Exact text equality. -/
  | textEq (field : PaneField String) (value : String)
  /-- Unicode prefix with no locale conversion or normalization. -/
  | textPrefix (field : PaneField String) (value : String)
  /-- Numeric inclusive lower bound. -/
  | natAtLeast (field : PaneField Nat) (value : Nat)
  /-- Boolean equality. -/
  | boolIs (field : PaneField Bool) (value : Bool)
  /-- Test the names of distinct sessions containing this pane. -/
  | sessions (quantifier : Quantifier) (namePrefix : String)
  /-- Test the activity of this pane's window in each session slot. -/
  | links (quantifier : Quantifier) (active : Bool)
  /-- Test attached client names in the containing sessions. -/
  | clients (quantifier : Quantifier) (namePrefix : String)
  /-- Require both criteria. -/
  | both (left right : PanePred)
  /-- Accept either criterion. -/
  | either (left right : PanePred)
  /-- Reverse the truth value of a criterion. -/
  | negate (predicate : PanePred)

namespace PanePred

/-- Compare the observed title with a literal prefix. -/
def titleStartsWith (text : String) : PanePred := .textPrefix .title text

/-- Match panes at least this many columns wide. -/
def widthAtLeast (columns : Nat) : PanePred := .natAtLeast .width columns

/-- Combine two criteria in receiver notation. -/
def and (p q : PanePred) : PanePred := .both p q

/-- Local semantics for a captured row and its complete observation. -/
@[expose] def eval (s : Snapshot) (pane : Pane) : PanePred → Bool
  | .textEq f v => f.read pane == v
  | .textPrefix f v => (f.read pane).startsWith v
  | .natAtLeast f n => decide (f.read pane ≥ n)
  | .boolIs f v => f.read pane == v
  | .sessions q t => q.test (s.sessionsContaining pane.id) (·.name.startsWith t)
  | .links q a => q.test (s.windowLinks.filter (·.windowId == pane.windowId)) (·.active == a)
  | .clients q t => q.test (s.clientsFor pane.id) (·.name.startsWith t)
  | .both a b => eval s pane a && eval s pane b
  | .either a b => eval s pane a || eval s pane b
  | .negate a => !eval s pane a

/-- Invert a predicate, cancelling one existing negation. -/
@[expose] def invert : PanePred → PanePred
  | .negate a => a
  | p => .negate p

/-- Remove redundant double negations, including inside conjunctions and disjunctions. -/
@[expose] def normalize : PanePred → PanePred
  | .negate p => p.normalize.invert
  | .both a b => .both a.normalize b.normalize
  | .either a b => .either a.normalize b.normalize
  | p => p

end PanePred

/--
Evaluate a {name}`PanePred` using only the associated snapshot, preserving row order and
origin. Use {name}`Selection.filter` for arbitrary local functions. Only expressions in
the closed language can be encoded for reuse.
-/
@[expose] def Selection.matching (s : Selection Pane) (p : PanePred) : Selection Pane :=
  s.filter fun row => p.eval s.snapshot row

/-- A reusable request. Execution always acquires the complete graph for its model. -/
inductive Query : Type → Type where
  /-- Fetch distinct physical panes in first observed order. -/
  | panes (predicate : PanePred) : Query Pane

/-- Apply a request to an already complete snapshot. No IO occurs. -/
def Query.evaluate (request : Query α) (s : Snapshot) : Selection α :=
  match request with
  | .panes p => s.panes.matching p

end Tmux
