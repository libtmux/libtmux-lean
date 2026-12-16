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
def Snapshot.sessionFor? (s : Snapshot) (client : AttachedClient) : Option Session :=
  client.sessionId.bind s.findSession?

/-- Clients attached to any session that contains this pane, once per client. -/
def Snapshot.clientsFor (s : Snapshot) (pane : PaneId) : Selection AttachedClient := Id.run do
  let mut out := #[]
  for session in s.sessionsContaining pane do
    out := out ++ (s.clientsIn session.id).toArray
  return ⟨s, out⟩

/-- Pure substring containment check for closed string predicates. -/
@[expose] def hasSubstring (haystack needle : String) : Bool :=
  needle.isEmpty || (haystack.splitOn needle).length > 1

/-- Inspectable criteria for a physical pane. All text comparisons are case sensitive. -/
inductive PanePred where
  /-- Exact text equality. -/
  | textEq (field : PaneField String) (value : String)
  /-- Unicode prefix with no locale conversion or normalization. -/
  | textPrefix (field : PaneField String) (value : String)
  /-- Case-sensitive substring match. -/
  | textContains (field : PaneField String) (value : String)
  /-- Numeric inclusive lower bound. -/
  | natAtLeast (field : PaneField Nat) (value : Nat)
  /-- Numeric inclusive upper bound. -/
  | natAtMost (field : PaneField Nat) (value : Nat)
  /-- Boolean equality. -/
  | boolIs (field : PaneField Bool) (value : Bool)
  /-- Match panes belonging to a specific physical window ID. -/
  | windowId (id : WindowId)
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

/-- Check whether the pane title contains a literal substring. -/
def titleContains (text : String) : PanePred := .textContains .title text

/-- Match panes at least this many columns wide. -/
def widthAtLeast (columns : Nat) : PanePred := .natAtLeast .width columns

/-- Match panes at least this many rows tall. -/
def heightAtLeast (rows : Nat) : PanePred := .natAtLeast .height rows

/-- Combine two criteria in receiver notation. -/
def and (p q : PanePred) : PanePred := .both p q

/-- Local semantics for a captured row and its complete observation. -/
@[expose] def eval (s : Snapshot) (pane : Pane) : PanePred → Bool
  | .textEq f v => f.read pane == v
  | .textPrefix f v => (f.read pane).startsWith v
  | .textContains f v => hasSubstring (f.read pane) v
  | .natAtLeast f n => decide (f.read pane ≥ n)
  | .natAtMost f n => decide (f.read pane ≤ n)
  | .boolIs f v => f.read pane == v
  | .windowId id => pane.windowId == id
  | .sessions q t => q.test (s.sessionsContaining pane.id) (·.name.startsWith t)
  | .links q a => q.test (s.windowLinksFor pane.windowId) (·.active == a)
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

/-- Inspectable criteria for a tmux session. All text comparisons are case sensitive. -/
inductive SessionPred where
  /-- Exact session name match. -/
  | nameEq (value : String)
  /-- Prefix session name match. -/
  | namePrefix (value : String)
  /-- Substring session name match. -/
  | nameContains (value : String)
  /-- Test activity across the session's window placements. -/
  | links (quantifier : Quantifier) (active : Bool)
  /-- Test attached client names in this session. -/
  | clients (quantifier : Quantifier) (namePrefix : String)
  /-- Require both criteria. -/
  | both (left right : SessionPred)
  /-- Accept either criterion. -/
  | either (left right : SessionPred)
  /-- Reverse the truth value of a criterion. -/
  | negate (predicate : SessionPred)

namespace SessionPred

/-- Evaluate a session criterion against a captured observation. -/
@[expose] def eval (s : Snapshot) (session : Session) : SessionPred → Bool
  | .nameEq v => session.name == v
  | .namePrefix v => session.name.startsWith v
  | .nameContains v => hasSubstring session.name v
  | .links q a => q.test (s.windowLinksIn session.id) (·.active == a)
  | .clients q t => q.test (s.clientsIn session.id) (·.name.startsWith t)
  | .both a b => eval s session a && eval s session b
  | .either a b => eval s session a || eval s session b
  | .negate a => !eval s session a

/-- Invert a session predicate, cancelling one existing negation. -/
@[expose] def invert : SessionPred → SessionPred
  | .negate a => a
  | p => .negate p

/-- Remove redundant double negations from a session predicate. -/
@[expose] def normalize : SessionPred → SessionPred
  | .negate p => p.normalize.invert
  | .both a b => .both a.normalize b.normalize
  | .either a b => .either a.normalize b.normalize
  | p => p

end SessionPred

/-- Evaluate a {name}`SessionPred` locally without touching tmux. -/
@[expose] def Selection.matchingSessions (s : Selection Session) (p : SessionPred) :
    Selection Session :=
  s.filter fun row => p.eval s.snapshot row

/-- A physical window field indexed by its value type. -/
inductive WindowField : Type → Type where
  /-- Window name. -/
  | name : WindowField String
  /-- Window width in cells. -/
  | width : WindowField Nat
  /-- Window height in cells. -/
  | height : WindowField Nat

/-- Read a physical window field without conversion. -/
@[expose] def WindowField.read {α : Type} (f : WindowField α) (w : Window) : α :=
  match f with
  | .name => w.name
  | .width => w.width
  | .height => w.height

/-- Stable token used in saved window criteria. -/
def WindowField.token {α : Type} (f : WindowField α) : String :=
  match f with
  | .name => "name"
  | .width => "width"
  | .height => "height"

/-- Inspectable criteria for a physical window. All text comparisons are case sensitive. -/
inductive WindowPred where
  /-- Exact text equality. -/
  | textEq (field : WindowField String) (value : String)
  /-- Prefix text match. -/
  | textPrefix (field : WindowField String) (value : String)
  /-- Substring text match. -/
  | textContains (field : WindowField String) (value : String)
  /-- Numeric inclusive lower bound. -/
  | natAtLeast (field : WindowField Nat) (value : Nat)
  /-- Numeric inclusive upper bound. -/
  | natAtMost (field : WindowField Nat) (value : Nat)
  /-- Test placement activity across sessions linked to this window. -/
  | links (quantifier : Quantifier) (active : Bool)
  /-- Test physical panes belonging to this window. -/
  | panes (quantifier : Quantifier) (dead : Bool)
  /-- Require both criteria. -/
  | both (left right : WindowPred)
  /-- Accept either criterion. -/
  | either (left right : WindowPred)
  /-- Reverse the truth value of a criterion. -/
  | negate (predicate : WindowPred)

namespace WindowPred

/-- Evaluate a window criterion against a captured observation. -/
@[expose] def eval (s : Snapshot) (window : Window) : WindowPred → Bool
  | .textEq f v => f.read window == v
  | .textPrefix f v => (f.read window).startsWith v
  | .textContains f v => hasSubstring (f.read window) v
  | .natAtLeast f n => decide (f.read window ≥ n)
  | .natAtMost f n => decide (f.read window ≤ n)
  | .links q a => q.test (s.windowLinksFor window.id) (·.active == a)
  | .panes q d => q.test (s.panesIn window.id) (·.dead == d)
  | .both a b => eval s window a && eval s window b
  | .either a b => eval s window a || eval s window b
  | .negate a => !eval s window a

/-- Invert a window predicate, cancelling one existing negation. -/
@[expose] def invert : WindowPred → WindowPred
  | .negate a => a
  | p => .negate p

/-- Remove redundant double negations from a window predicate. -/
@[expose] def normalize : WindowPred → WindowPred
  | .negate p => p.normalize.invert
  | .both a b => .both a.normalize b.normalize
  | .either a b => .either a.normalize b.normalize
  | p => p

end WindowPred

/-- Evaluate a {name}`WindowPred` locally without touching tmux. -/
@[expose] def Selection.matchingWindows (s : Selection Window) (p : WindowPred) :
    Selection Window :=
  s.filter fun row => p.eval s.snapshot row

/-- Inspectable criteria for an attached tmux client. -/
inductive ClientPred where
  /-- Exact client name match. -/
  | nameEq (value : String)
  /-- Prefix client name match. -/
  | namePrefix (value : String)
  /-- Substring client name match. -/
  | nameContains (value : String)
  /-- Whether the client is attached to a resolved session. -/
  | attached (isAttached : Bool)
  /-- Prefix match against the client's attached session name (false when unattached). -/
  | sessionNamePrefix (value : String)
  /-- Require both criteria. -/
  | both (left right : ClientPred)
  /-- Accept either criterion. -/
  | either (left right : ClientPred)
  /-- Reverse the truth value of a criterion. -/
  | negate (predicate : ClientPred)

namespace ClientPred

/-- Evaluate a client criterion against a captured observation. -/
@[expose] def eval (s : Snapshot) (client : AttachedClient) : ClientPred → Bool
  | .nameEq v => client.name == v
  | .namePrefix v => client.name.startsWith v
  | .nameContains v => hasSubstring client.name v
  | .attached b => (s.sessionFor? client).isSome == b
  | .sessionNamePrefix v => (s.sessionFor? client).any (·.name.startsWith v)
  | .both a b => eval s client a && eval s client b
  | .either a b => eval s client a || eval s client b
  | .negate a => !eval s client a

/-- Invert a client predicate, cancelling one existing negation. -/
@[expose] def invert : ClientPred → ClientPred
  | .negate a => a
  | p => .negate p

/-- Remove redundant double negations from a client predicate. -/
@[expose] def normalize : ClientPred → ClientPred
  | .negate p => p.normalize.invert
  | .both a b => .both a.normalize b.normalize
  | .either a b => .either a.normalize b.normalize
  | p => p

end ClientPred

/-- Evaluate a {name}`ClientPred` locally without touching tmux. -/
@[expose] def Selection.matchingClients (s : Selection AttachedClient) (p : ClientPred) :
    Selection AttachedClient :=
  s.filter fun row => p.eval s.snapshot row

/-- A reusable request. Execution always acquires the complete graph for its model. -/
inductive Query : Type → Type where
  /-- Fetch distinct physical panes in first observed order. -/
  | panes (predicate : PanePred) : Query Pane
  /-- Fetch sessions in listing order. -/
  | sessions (predicate : SessionPred) : Query Session
  /-- Fetch distinct physical windows in first observed order. -/
  | windows (predicate : WindowPred) : Query Window
  /-- Fetch attached clients in listing order. -/
  | clients (predicate : ClientPred) : Query AttachedClient

/-- Normalize the inner predicate of any typed query without changing results. -/
@[expose] def Query.normalize : {α : Type} → Query α → Query α
  | _, .panes p => .panes p.normalize
  | _, .sessions p => .sessions p.normalize
  | _, .windows p => .windows p.normalize
  | _, .clients p => .clients p.normalize

/-- Apply a request to an already complete snapshot. No IO occurs. -/
@[expose] def Query.evaluate : {α : Type} → Query α → Snapshot → Selection α
  | _, .panes p, s => s.panes.matching p
  | _, .sessions p, s => s.sessions.matchingSessions p
  | _, .windows p, s => s.windows.matchingWindows p
  | _, .clients p, s => s.attachedClients.matchingClients p

end Tmux
