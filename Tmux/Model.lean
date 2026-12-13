module

public import Tmux.Support.Versions
public import Std.Data.HashMap

/-! Identities, physical rows and session-specific placements. -/

public section
namespace Tmux

/-- Object kinds have different native target prefixes. -/
inductive Kind where
  /-- A session, written {lit}`$N`. -/
  | session
  /-- A window, written {lit}`@N`. -/
  | window
  /-- A pane, written {lit}`%N`. -/
  | pane
deriving Repr, DecidableEq

/-- The native target prefix used by this kind of object. -/
@[expose] def Kind.sigil : Kind → Char
  | .session => '$'
  | .window => '@'
  | .pane => '%'

/-- A server-local identity. Only a connection can resolve it to a command target. -/
structure Id (kind : Kind) where
  /-- Native unsigned number. -/
  value : Nat
deriving Repr, DecidableEq, BEq, Hashable, ReflBEq, LawfulBEq

/-- Session identity, independent of its name. -/
abbrev SessionId := Id .session
/-- Window identity, independent of session and index. -/
abbrev WindowId := Id .window
/-- Pane identity, independent of its window or index. -/
abbrev PaneId := Id .pane

/-- Encode a typed ID as a tmux target. -/
@[expose] def Id.render {k : Kind} (id : Id k) : String :=
  String.singleton k.sigil ++ toString id.value

/-- Use the canonical tmux target spelling when an ID appears in text. -/
instance {k : Kind} : ToString (Id k) := ⟨Id.render⟩

/-- Decode a canonical unsigned decimal within an explicit bound. -/
@[expose] def decimal? (s : String) (limit : Nat := 4294967295) : Option Nat := do
  guard (s.utf8ByteSize ≤ 20)
  let n ← s.toNat?
  guard (n ≤ limit && toString n == s)
  return n

/-- Require the right prefix, a decimal unsigned 32-bit number and no padding. -/
@[expose] def Id.parse? (k : Kind) (s : String) : Option (Id k) := do
  let n ← decimal? (s.drop 1).toString
  let id : Id k := ⟨n⟩
  if id.render = s then return id else none

/-- A session in one observation. -/
structure Session where
  /-- Stable identity within the observed server. -/
  id : SessionId
  /-- Name at observation time. -/
  name : String
deriving Repr, DecidableEq, BEq

/-- One placement of a window in a session. -/
structure WindowLink where
  /-- Owner of this placement. -/
  sessionId : SessionId
  /-- Window shared by all its links. -/
  windowId : WindowId
  /-- Session-local slot. -/
  index : Nat
  /-- Whether this window is current in this session. -/
  active : Bool
deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq

/-- A physical window. Its index and active state belong to a {name}`WindowLink`. -/
structure Window where
  /-- Stable window identity. -/
  id : WindowId
  /-- Observed window name. -/
  name : String
  /-- Width in terminal cells. -/
  width : Nat
  /-- Height in terminal cells. -/
  height : Nat
deriving Repr, DecidableEq, BEq

/-- One physical pane, regardless of how often its window is linked. -/
structure Pane where
  /-- Stable identity in this server. -/
  id : PaneId
  /-- Containing window at acquisition. -/
  windowId : WindowId
  /-- Title as reported by tmux. -/
  title : String
  /-- Width in cells. -/
  width : Nat
  /-- Height in cells. -/
  height : Nat
  /-- Current pane of the window. -/
  active : Bool
  /-- A terminated process retained by tmux. -/
  dead : Bool
deriving Repr, DecidableEq, BEq

/-- A contextual appearance of a pane under a particular window link. -/
structure PaneOccurrence where
  /-- Placement under which tmux reported this pane. -/
  link : WindowLink
  /-- Physical pane. -/
  pane : Pane
deriving Repr, DecidableEq, BEq

/-- A client reported by {lit}`list-clients`. The name may be reused after disconnect. -/
structure AttachedClient where
  /-- TTY path or control client name. -/
  name : String
  /-- Process ID from the server's observation. -/
  pid : Nat
  /-- Attached session, when present. -/
  sessionId : Option SessionId
deriving Repr, DecidableEq, BEq

/-- Identity evidence for one observation. It cannot establish future liveness. -/
structure Daemon where
  /-- Daemon release, independent of the client. -/
  version : Version
  /-- Process ID. -/
  pid : Nat
  /-- Start time in Unix seconds. -/
  started : Nat
deriving Repr, DecidableEq

/-- Acquisition interval and daemon. The complete graph may span several instants. -/
structure Acquisition where
  /-- First monotonic millisecond of acquisition. -/
  startMs : Nat
  /-- Last monotonic millisecond of acquisition. -/
  endMs : Nat
  /-- Server evidence for the listings. -/
  daemon : Daemon
deriving Repr, DecidableEq

namespace Internal

/-- Ordered index, keyed by stable identity. -/
structure Table (κ α : Type) [BEq κ] [Hashable κ] where
  /-- First occurrence order. -/
  rows : Array α := #[]
  /-- Shared row by identity. -/
  index : Std.HashMap κ α := {}

variable {κ α : Type} [BEq κ] [Hashable κ] [BEq α]

/-- Reject contradictory duplicates, retaining the order of the first occurrence. -/
@[expose] def Table.add (t : Table κ α) (k : κ) (row : α) : Except Error (Table κ α) :=
  match t.index[k]? with
  | some prev =>
    if prev == row then .ok t
    else .error (.observation "conflicting rows for one ID")
  | none => .ok ⟨t.rows.push row, t.index.insert k row⟩

/-- Normalize shared entities before publishing the graph. -/
@[expose] def Table.normalize (key : α → κ) (rows : Array α) : Except Error (Table κ α) :=
  rows.foldlM (fun t row => t.add (key row) row) ({} : Table κ α)

end Internal

/-- The four listings before validation. Each window and pane row has link context. -/
structure Listings where
  /-- Each session appears once. -/
  sessions : Array Session
  /-- Every session placement and its window. -/
  windows : Array (WindowLink × Window)
  /-- All contextual appearances, including shared windows. -/
  panes : Array PaneOccurrence
  /-- All clients in this observation. -/
  clients : Array AttachedClient

/-- A complete, immutable server graph. Offline snapshots have no connection authority. -/
structure Snapshot where
  /-- Keeps normalized entities and their occurrence lists behind the same validation. -/
  private mk ::
  /-- Acquisition metadata for a live graph. -/
  acquisition : Option Acquisition
  /--
  A live connection anchors its snapshots here. Purely constructed graphs have no effect authority.
  -/
  private origin : Option (IO.Ref Unit)
  /-- Sessions indexed independently of their names. -/
  private sessionTable : Internal.Table SessionId Session
  /-- Windows normalized across placements while keeping first observation order. -/
  private windowTable : Internal.Table WindowId Window
  /-- Physical panes indexed once even when linked through several sessions. -/
  private paneTable : Internal.Table PaneId Pane
  /-- Placements retain each session's index and active-window state. -/
  private links : Array WindowLink
  /-- Preserve the full native traversal for callers that need session context. -/
  private occurrences : Array PaneOccurrence
  /-- Observed attached clients, separate from client processes launched to collect metadata. -/
  private clients : Array AttachedClient

namespace Snapshot

/-- A slot is unique in a session. The window it links can still occur elsewhere. -/
private abbrev Slot := SessionId × Nat

/-- Check each session's coverage while indexing its occupied slots. -/
private structure Placements where
  /-- Context retained for checking the subsequent pane listing. -/
  slots : Std.HashMap Slot WindowLink := {}
  /-- Sessions that have appeared in the window listing. -/
  linked : Std.HashMap SessionId Unit := {}

/-- Reject an unmatched parent or an occupied slot before extending the index. -/
private def place (ss : Internal.Table SessionId Session) (index : Placements)
    (pair : WindowLink × Window) : Except Error Placements := do
  let (l, w) := pair
  unless ss.index.contains l.sessionId && l.windowId == w.id do
    throw (.observation "invalid window link")
  let slot := (l.sessionId, l.index)
  if index.slots.contains slot then throw (.observation "duplicate window slot")
  return ⟨index.slots.insert slot l, index.linked.insert l.sessionId ()⟩

/-- Count every physical pane once per link, including windows shared across sessions. -/
private def expected (data : Listings) (ps : Internal.Table PaneId Pane) : Except Error Nat := do
  let mut counts : Std.HashMap WindowId Nat := {}
  for p in ps.rows do counts := counts.insert p.windowId (counts.getD p.windowId 0 + 1)
  let mut total := 0
  for (_, w) in data.windows do
    let count := counts.getD w.id 0
    if count == 0 then throw (.observation "window without panes")
    total := total + count
  return total

/-- A physical pane can appear only once at each observed placement. -/
private abbrev Appearances := Std.HashMap (Slot × PaneId) Unit

/-- Require the complete observed link, including its active flag, to match the window listing. -/
private def observe (index : Placements) (seen : Appearances) (o : PaneOccurrence) :
    Except Error Appearances := do
  let slot := (o.link.sessionId, o.link.index)
  unless index.slots[slot]? == some o.link && o.pane.windowId == o.link.windowId do
    throw (.observation "pane link changed")
  if seen.contains (slot, o.pane.id) then throw (.observation "duplicate pane in a slot")
  return seen.insert (slot, o.pane.id) ()

/-- An unattached client has no parent to resolve. -/
private def known (ss : Internal.Table SessionId Session) (client : AttachedClient) : Bool :=
  match client.sessionId with
  | some id => ss.index.contains id
  | none => true

/-- Validate all four listings. Offline rows can be queried but cannot issue commands. -/
def ofListings (data : Listings) : Except Error Snapshot := do
  let ss ← Internal.Table.normalize Session.id data.sessions
  let ws ← Internal.Table.normalize Window.id (data.windows.map Prod.snd)
  let ps ← Internal.Table.normalize Pane.id (data.panes.map PaneOccurrence.pane)
  if ss.rows.size != data.sessions.size then throw (.observation "duplicate session")
  let index ← data.windows.foldlM (place ss) {}
  unless index.linked.size == ss.rows.size do throw (.observation "session without links")
  let total ← expected data ps
  let seen ← data.panes.foldlM (observe index) {}
  unless total == seen.size do throw (.observation "incomplete pane coverage")
  unless data.clients.all (known ss) do throw (.observation "unknown client session")
  return ⟨none, none, ss, ws, ps, data.windows.map Prod.fst, data.panes, data.clients⟩

/-- Test membership in this observation, without querying a server. -/
def has (s : Snapshot) {k : Kind} (id : Id k) : Bool :=
  match k with
  | .session => s.sessionTable.index.contains id
  | .window => s.windowTable.index.contains id
  | .pane => s.paneTable.index.contains id

/-- Retrieve an observed pane by ID. -/
def findPane? (s : Snapshot) (id : PaneId) : Option Pane := s.paneTable.index[id]?

end Snapshot

/-- Associate a validated graph with a fresh connection identity. -/
def Internal.stamp (s : Snapshot) (token : IO.Ref Unit) (times : Acquisition) : Snapshot :=
  { s with origin := some token, acquisition := some times }

/-- Compare tokens by reference identity, never by display names. -/
def Internal.belongs (s : Snapshot) (token : IO.Ref Unit) : BaseIO Bool := do
  let some owner := s.origin | return false
  owner.ptrEq token

/--
An ordered result over an immutable {name}`Snapshot`. Reading, projecting and counting
observe the same data. The snapshot stays available for relation lookups and target resolution.
-/
structure Selection (α : Type) where
  /-- Observation supplying this selection. -/
  snapshot : Snapshot
  /-- Ordered rows, with no implicit refresh. -/
  toArray : Array α

namespace Selection

/--
Keep the rows that satisfy the Boolean predicate, in their original order.
The returned {name}`Selection` shares this {name}`Snapshot`. Filtering and iterating
never start tmux, even after the connection closes.
-/
@[expose] def filter (s : Selection α) (p : α → Bool) : Selection α :=
  { s with toArray := s.toArray.filter p }

/-- Number of selected rows. -/
def size (s : Selection α) := s.toArray.size

/-- Test for an empty selection. -/
def isEmpty (s : Selection α) := s.toArray.isEmpty

/-- Read the first row, making no uniqueness claim. -/
def first? (s : Selection α) := s.toArray[0]?

/--
Require exactly one row. An empty selection yields {name}`CardinalityError.empty`.
Multiple matches yield {name}`CardinalityError.many` with the observed count.
Use {name}`Selection.first?` only when the first result is sufficient.
-/
@[expose] def one (s : Selection α) : Except CardinalityError α :=
  if h : s.toArray.size = 1 then .ok s.toArray[0] else
    if s.toArray.size = 0 then .error .empty else .error (.many s.toArray.size)

/--
Allow zero or one match. The empty result is {lit}`.ok none`. Two or more rows return
{name}`TooMany` with their count. Use {name}`Selection.one` when a match is required.
-/
@[expose] def one? (s : Selection α) : Except TooMany (Option α) :=
  match s.one with
  | .ok a => .ok (some a)
  | .error .empty => .ok none
  | .error (.many n) => .error ⟨n⟩

/-- Does at least one row match? False for an empty selection. -/
def any (s : Selection α) (p : α → Bool) := s.toArray.any p

/-- Does every row match? True for an empty selection. -/
def all (s : Selection α) (p : α → Bool) := s.toArray.all p

/-- Does no row match? True for an empty selection. -/
def none (s : Selection α) (p : α → Bool) := !s.any p

/-- A fresh pure iterator over the same observation. -/
def iter (s : Selection α) := s.toArray.iter

end Selection

namespace Snapshot

/-- All sessions in listing order. -/
def sessions (s : Snapshot) : Selection Session := ⟨s, s.sessionTable.rows⟩

/-- All distinct physical windows. -/
def windows (s : Snapshot) : Selection Window := ⟨s, s.windowTable.rows⟩

/--
Select each physical pane once, in first-observed order. A shared window can put one
{name}`Pane` in several sessions. Resolve those appearances through {name}`PaneOccurrence`.
-/
def panes (s : Snapshot) : Selection Pane := ⟨s, s.paneTable.rows⟩

/-- Every placement under its session. -/
def windowLinks (s : Snapshot) : Selection WindowLink := ⟨s, s.links⟩

/-- Every contextual pane appearance. -/
def paneOccurrences (s : Snapshot) : Selection PaneOccurrence := ⟨s, s.occurrences⟩

/-- Clients present during acquisition. -/
def attachedClients (s : Snapshot) : Selection AttachedClient := ⟨s, s.clients⟩

/-- Placements in a session, including repeated windows. -/
def windowLinksIn (s : Snapshot) (id : SessionId) := s.windowLinks.filter (·.sessionId == id)

/-- Distinct windows reached through a session's links. -/
def windowsLinkedTo (s : Snapshot) (id : SessionId) :=
  s.windows.filter fun w => (s.windowLinksIn id).any (·.windowId == w.id)

/-- Distinct panes belonging to a window. -/
def panesIn (s : Snapshot) (id : WindowId) := s.panes.filter (·.windowId == id)

/-- All sessions containing the observed pane through a window link. -/
def sessionsContaining (s : Snapshot) (id : PaneId) :=
  s.sessions.filter fun session =>
    match s.findPane? id with
    | some p => (s.windowLinksIn session.id).any (·.windowId == p.windowId)
    | none => false

end Snapshot
end Tmux
