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

/-- Quantification over a complete, possibly empty, relationship. -/
inductive Quantifier where
  /-- At least one row matches. -/
  | any
  /-- All rows match, including on an empty relation. -/
  | all
  /-- No rows match, including on an empty relation. -/
  | noneMatch
deriving Repr, DecidableEq

/-- Interpret a quantifier without consulting a live server. -/
def Quantifier.test (q : Quantifier) (rows : Selection α) (p : α → Bool) : Bool :=
  match q with
  | .any => rows.any p
  | .all => rows.all p
  | .noneMatch => rows.noneMatch p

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

/-- Generic Boolean formula over entity-specific atomic predicates. -/
inductive Pred (α : Type) where
  /-- An atomic entity predicate. -/
  | atom (value : α)
  /-- Require both criteria. -/
  | both (left right : Pred α)
  /-- Accept either criterion. -/
  | either (left right : Pred α)
  /-- Reverse the truth value of a criterion. -/
  | negate (predicate : Pred α)
deriving Repr, DecidableEq

/-- Typeclass interpreting entity-specific atomic predicates against a snapshot. -/
class Matches (Row : Type) (Atom : Type) where
  /-- Evaluate one atomic criterion for a row inside a complete observation. -/
  evalAtom : Snapshot → Row → Atom → Bool

namespace Pred

/-- Combine two criteria in receiver notation. -/
def and (p q : Pred α) : Pred α := .both p q

/-- Accept either criterion in receiver notation. -/
def or (p q : Pred α) : Pred α := .either p q

/-- Negate a criterion in receiver notation. -/
def not (p : Pred α) : Pred α := .negate p

/-- Check whether any atom satisfies {lit}`f`. -/
@[expose] def anyAtom (f : α → Bool) : Pred α → Bool
  | .atom a => f a
  | .both a b => anyAtom f a || anyAtom f b
  | .either a b => anyAtom f a || anyAtom f b
  | .negate a => anyAtom f a

/-- Local semantics for a captured row and its complete observation. -/
@[expose] def eval {Row Atom : Type} [Matches Row Atom] (s : Snapshot) (row : Row) :
    Pred Atom → Bool
  | .atom a => Matches.evalAtom s row a
  | .both a b => eval s row a && eval s row b
  | .either a b => eval s row a || eval s row b
  | .negate a => !eval s row a

/-- Invert a predicate, cancelling one existing negation. -/
@[expose] def invert : Pred α → Pred α
  | .negate a => a
  | p => .negate p

/-- Remove redundant double negations, including inside conjunctions and disjunctions. -/
@[expose] def normalize : Pred α → Pred α
  | .negate p => p.normalize.invert
  | .both a b => .both a.normalize b.normalize
  | .either a b => .either a.normalize b.normalize
  | p => p

end Pred

/--
Evaluate a {name}`Pred` using only the associated snapshot, preserving row order and
origin. Use {name}`Selection.filter` for arbitrary local functions. Only expressions in
the closed language can be encoded for reuse.
-/
@[expose] def Selection.matching {Row Atom : Type} [Matches Row Atom]
    (s : Selection Row) (p : Pred Atom) : Selection Row :=
  s.filter fun row => p.eval s.snapshot row

/-- Atomic inspectable criteria for a physical pane. All text comparisons are case sensitive. -/
inductive PaneAtom where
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

/-- Pane predicate formula over {name}`PaneAtom`. -/
abbrev PanePred := Pred PaneAtom

/-- Interpret atomic pane criteria against a complete snapshot. -/
instance : Matches Pane PaneAtom where
  evalAtom s pane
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

namespace PanePred

/-- Exact text equality. -/
def textEq (f : PaneField String) (v : String) : PanePred := .atom (.textEq f v)

/-- Unicode prefix match. -/
def textPrefix (f : PaneField String) (v : String) : PanePred := .atom (.textPrefix f v)

/-- Case-sensitive substring match. -/
def textContains (f : PaneField String) (v : String) : PanePred := .atom (.textContains f v)

/-- Numeric inclusive lower bound. -/
def natAtLeast (f : PaneField Nat) (n : Nat) : PanePred := .atom (.natAtLeast f n)

/-- Numeric inclusive upper bound. -/
def natAtMost (f : PaneField Nat) (n : Nat) : PanePred := .atom (.natAtMost f n)

/-- Boolean equality. -/
def boolIs (f : PaneField Bool) (v : Bool) : PanePred := .atom (.boolIs f v)

/-- Match panes belonging to a specific physical window ID. -/
def windowId (id : WindowId) : PanePred := .atom (.windowId id)

/-- Test the names of distinct sessions containing this pane. -/
def sessions (q : Quantifier) (namePrefix : String) : PanePred := .atom (.sessions q namePrefix)

/-- Test the activity of this pane's window in each session slot. -/
def links (q : Quantifier) (active : Bool) : PanePred := .atom (.links q active)

/-- Test attached client names in the containing sessions. -/
def clients (q : Quantifier) (namePrefix : String) : PanePred := .atom (.clients q namePrefix)

/-- Compare the observed title with a literal prefix. -/
def titleStartsWith (text : String) : PanePred := textPrefix .title text

/-- Check whether the pane title contains a literal substring. -/
def titleContains (text : String) : PanePred := textContains .title text

/-- Match panes at least this many columns wide. -/
def widthAtLeast (columns : Nat) : PanePred := natAtLeast .width columns

/-- Match panes at least this many rows tall. -/
def heightAtLeast (rows : Nat) : PanePred := natAtLeast .height rows

/-- Match active or inactive panes. -/
def active (v : Bool := true) : PanePred := boolIs .active v

/-- Match dead or live panes. -/
def dead (v : Bool := true) : PanePred := boolIs .dead v

/-- True when any atom inspects sessions, window links or attached clients. -/
def needsRelations (p : PanePred) : Bool :=
  p.anyAtom fun
    | .sessions .. | .links .. | .clients .. => true
    | _ => false

end PanePred

/-- Atomic inspectable criteria for a tmux session. All text comparisons are case sensitive. -/
inductive SessionAtom where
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

/-- Session predicate formula over {name}`SessionAtom`. -/
abbrev SessionPred := Pred SessionAtom

/-- Interpret atomic session criteria against a complete snapshot. -/
instance : Matches Session SessionAtom where
  evalAtom s session
    | .nameEq v => session.name == v
    | .namePrefix v => session.name.startsWith v
    | .nameContains v => hasSubstring session.name v
    | .links q a => q.test (s.windowLinksIn session.id) (·.active == a)
    | .clients q t => q.test (s.clientsIn session.id) (·.name.startsWith t)

namespace SessionPred

/-- Exact session name match. -/
def nameEq (v : String) : SessionPred := .atom (.nameEq v)

/-- Prefix session name match. -/
def namePrefix (v : String) : SessionPred := .atom (.namePrefix v)

/-- Substring session name match. -/
def nameContains (v : String) : SessionPred := .atom (.nameContains v)

/-- Test activity across the session's window placements. -/
def links (q : Quantifier) (active : Bool) : SessionPred := .atom (.links q active)

/-- Test attached client names in this session. -/
def clients (q : Quantifier) (namePrefix : String) : SessionPred := .atom (.clients q namePrefix)

/-- True when any atom inspects window links or attached clients. -/
def needsRelations (p : SessionPred) : Bool :=
  p.anyAtom fun
    | .links .. | .clients .. => true
    | _ => false

end SessionPred

/-- Atomic inspectable criteria for a physical window. All text comparisons are case sensitive. -/
inductive WindowAtom where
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

/-- Window predicate formula over {name}`WindowAtom`. -/
abbrev WindowPred := Pred WindowAtom

/-- Interpret atomic window criteria against a complete snapshot. -/
instance : Matches Window WindowAtom where
  evalAtom s window
    | .textEq f v => f.read window == v
    | .textPrefix f v => (f.read window).startsWith v
    | .textContains f v => hasSubstring (f.read window) v
    | .natAtLeast f n => decide (f.read window ≥ n)
    | .natAtMost f n => decide (f.read window ≤ n)
    | .links q a => q.test (s.windowLinksFor window.id) (·.active == a)
    | .panes q d => q.test (s.panesIn window.id) (·.dead == d)

namespace WindowPred

/-- Exact text equality. -/
def textEq (f : WindowField String) (v : String) : WindowPred := .atom (.textEq f v)

/-- Prefix text match. -/
def textPrefix (f : WindowField String) (v : String) : WindowPred := .atom (.textPrefix f v)

/-- Substring text match. -/
def textContains (f : WindowField String) (v : String) : WindowPred := .atom (.textContains f v)

/-- Numeric inclusive lower bound. -/
def natAtLeast (f : WindowField Nat) (n : Nat) : WindowPred := .atom (.natAtLeast f n)

/-- Numeric inclusive upper bound. -/
def natAtMost (f : WindowField Nat) (n : Nat) : WindowPred := .atom (.natAtMost f n)

/-- Test placement activity across sessions linked to this window. -/
def links (q : Quantifier) (active : Bool) : WindowPred := .atom (.links q active)

/-- Test physical panes belonging to this window. -/
def panes (q : Quantifier) (dead : Bool) : WindowPred := .atom (.panes q dead)

/-- True when any atom inspects window links or physical panes. -/
def needsRelations (p : WindowPred) : Bool :=
  p.anyAtom fun
    | .links .. | .panes .. => true
    | _ => false

end WindowPred

/-- Atomic inspectable criteria for an attached tmux client. -/
inductive ClientAtom where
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

/-- Client predicate formula over {name}`ClientAtom`. -/
abbrev ClientPred := Pred ClientAtom

/-- Interpret atomic client criteria against a complete snapshot. -/
instance : Matches AttachedClient ClientAtom where
  evalAtom s client
    | .nameEq v => client.name == v
    | .namePrefix v => client.name.startsWith v
    | .nameContains v => hasSubstring client.name v
    | .attached b => (s.sessionFor? client).isSome == b
    | .sessionNamePrefix v => (s.sessionFor? client).any (·.name.startsWith v)

namespace ClientPred

/-- Exact client name match. -/
def nameEq (v : String) : ClientPred := .atom (.nameEq v)

/-- Prefix client name match. -/
def namePrefix (v : String) : ClientPred := .atom (.namePrefix v)

/-- Substring client name match. -/
def nameContains (v : String) : ClientPred := .atom (.nameContains v)

/-- Whether the client is attached to a resolved session. -/
def attached (isAttached : Bool) : ClientPred := .atom (.attached isAttached)

/-- Prefix match against the client's attached session name (false when unattached). -/
def sessionNamePrefix (v : String) : ClientPred := .atom (.sessionNamePrefix v)

/-- True when any atom resolves the client's attached session. -/
def needsRelations (p : ClientPred) : Bool :=
  p.anyAtom fun
    | .attached .. | .sessionNamePrefix .. => true
    | _ => false

end ClientPred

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

/-- True when evaluating the query requires cross-entity relationships. -/
def Query.needsRelations : {α : Type} → Query α → Bool
  | _, .panes p => p.needsRelations
  | _, .sessions p => p.needsRelations
  | _, .windows p => p.needsRelations
  | _, .clients p => p.needsRelations

/-- Normalize the inner predicate of any typed query without changing results. -/
@[expose] def Query.normalize : {α : Type} → Query α → Query α
  | _, .panes p => .panes p.normalize
  | _, .sessions p => .sessions p.normalize
  | _, .windows p => .windows p.normalize
  | _, .clients p => .clients p.normalize

/-- Apply a request to an already complete snapshot. No IO occurs. -/
@[expose] def Query.evaluate : {α : Type} → Query α → Snapshot → Selection α
  | _, .panes p, s => s.panes.matching p
  | _, .sessions p, s => s.sessions.matching p
  | _, .windows p, s => s.windows.matching p
  | _, .clients p, s => s.attachedClients.matching p

end Tmux
