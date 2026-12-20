module

public import Tmux.Query
public import Tmux.Scope
import all Tmux.Scope
import all Tmux.Model

/-! Explicit acquisition, target resolution and the first structural operations. -/

public section
namespace Tmux.Connection
open Internal

/--
Decode the selected schema from bounded native output and charge parsing to the same deadline.
-/
private def listing (c : Connection) (b : Budget) {k : Format.Source}
    (schema : Format.Schema k α) : TmuxIO (Array α) := do
  TmuxIO.ofExcept (schema.validate c.daemon.version)
  let bytes ← execute c b #[schema.command] false
  let rows ← TmuxIO.ofExcept (schema.decode bytes { bytes := b.stdoutLimit })
  b.check "listing" .response
  return rows

/--
Reads a metadata projection in native listing order. Validates every field against
the daemon before starting a client. Composing {name}`Format.paneModal` with a
core field still requires tmux 3.8. The result alone cannot issue commands.
-/
def project (c : Connection) {k : Format.Source} (schema : Format.Schema k α)
    (request : RequestOptions := {}) : TmuxIO (Array α) := do
  listing c (← budget request) schema

/-- Check and strip a literal wire prefix without advancing past mismatches. -/
private def stripRawPrefix (bytes prefixBytes : ByteArray) : Option ByteArray :=
  if bytes.extract 0 prefixBytes.size == prefixBytes then
    some (bytes.extract prefixBytes.size bytes.size)
  else none

/-- Time four separate server listings and bind a consistent graph to this connection. -/
private def acquireSeparate (c : Connection) (b : Budget) : TmuxIO Snapshot := do
  let start ← IO.monoMsNow
  let sessions ← listing c b Format.sessions
  let windows ← listing c b Format.windows
  let panes ← listing c b Format.panes
  let clients ← listing c b Format.clients
  let graph ← TmuxIO.ofExcept (Snapshot.ofListings ⟨sessions, windows, panes, clients⟩)
  b.check "snapshot" .response
  return observed c graph start (← IO.monoMsNow)

/-- Time all four server listings in one nonce-framed compound call, falling back to four separate
listings if an {lit}`after-display-message` hook emits additional output. -/
private def acquire (c : Connection) (b : Budget) : TmuxIO Snapshot := do
  let start ← IO.monoMsNow
  TmuxIO.ofExcept (Format.sessions.validate c.daemon.version)
  TmuxIO.ofExcept (Format.windows.validate c.daemon.version)
  TmuxIO.ofExcept (Format.panes.validate c.daemon.version)
  TmuxIO.ofExcept (Format.clients.validate c.daemon.version)
  let raw ← IO.rand 0 0x7FFFFFFFFFFFFFFF
  let nonce := s!"@lt-{raw}"
  let s0 := s!"{nonce}-0"
  let s1 := s!"{nonce}-1"
  let s2 := s!"{nonce}-2"
  let s3 := s!"{nonce}-3"
  let s4 := s!"{nonce}-4"
  let items := #[
    #["show-hooks", "-g", "after-display-message"],
    #["display-message", "-p", s0],
    Format.sessions.command,
    #["display-message", "-p", s1],
    Format.windows.command,
    #["display-message", "-p", s2],
    Format.panes.command,
    #["display-message", "-p", s3],
    Format.clients.command,
    #["display-message", "-p", s4]
  ]
  let bytes ← execute c b items false
  let limits : Protocol.Bounds := { bytes := b.stdoutLimit }
  let b0 := (s0 ++ "\n").toUTF8
  let b1 := (s1 ++ "\n").toUTF8
  let b2 := (s2 ++ "\n").toUTF8
  let b3 := (s3 ++ "\n").toUTF8
  let b4 := (s4 ++ "\n").toUTF8
  let some afterHook := stripRawPrefix bytes "after-display-message\n".toUTF8
    | return ← acquireSeparate c b
  let some rest0 := stripRawPrefix afterHook b0
    | return ← acquireSeparate c b
  let .ok (sCells, rest1) := Protocol.decodeUntil Format.sessions.fields b1 rest0 limits
    | return ← acquireSeparate c b
  let .ok (wCells, rest2) := Protocol.decodeUntil Format.windows.fields b2 rest1 limits
    | return ← acquireSeparate c b
  let .ok (pCells, rest3) := Protocol.decodeUntil Format.panes.fields b3 rest2 limits
    | return ← acquireSeparate c b
  let .ok (cCells, rest4) := Protocol.decodeUntil Format.clients.fields b4 rest3 limits
    | return ← acquireSeparate c b
  unless rest4.isEmpty do
    return ← acquireSeparate c b
  let sessions ← TmuxIO.ofExcept (Format.sessions.decodeRows sCells)
  let windows ← TmuxIO.ofExcept (Format.windows.decodeRows wCells)
  let panes ← TmuxIO.ofExcept (Format.panes.decodeRows pCells)
  let clients ← TmuxIO.ofExcept (Format.clients.decodeRows cCells)
  let graph ← TmuxIO.ofExcept (Snapshot.ofListings ⟨sessions, windows, panes, clients⟩)
  b.check "snapshot" .response
  return observed c graph start (← IO.monoMsNow)

/-- Retry only a conflicting observation, once and within its original budget. -/
private def complete (c : Connection) (b : Budget) : TmuxIO Snapshot := do
  try acquire c b catch e =>
    match e with
    | .observation _ => acquire c b
    | _ => throw e

/--
Read sessions, window links, panes and attached clients across the daemon in one
nonce-framed compound client launch when local socket pinning holds and no
{lit}`after-display-message` hook interferes (falling back to four listings otherwise).
A conflict can repeat that pass once within the original deadline.

Filter {name}`Snapshot.panes` locally. Call {name}`Connection.paneRef` with this
snapshot and a selected ID before issuing a pane command.
-/
def snapshot (c : Connection) (request : RequestOptions := {}) : TmuxIO Snapshot := do
  complete c (← budget request)

/--
Validate the request before any client launch and evaluate it against a fresh
{name}`Connection.snapshot`. Resolve targets from the returned {name}`Selection.snapshot`.
See {name}`Query.explain` for acquisition cost and ordering.
-/
def fetch (c : Connection) (query : Query α) (request : RequestOptions := {}) :
    TmuxIO (Selection α) := do
  let b ← budget request
  TmuxIO.ofExcept query.validate
  let rows := query.evaluate (← complete c b)
  b.check "query" .response
  return rows

/-- Outcome of an idempotent ensure operation (such as creating or reusing a session or window). -/
inductive EnsureStatus where
  /-- A new object was created because no exact match existed. -/
  | created
  /-- An existing object matched exactly and was reused. -/
  | reused
deriving Repr, DecidableEq, BEq

/-- Result of an idempotent lifecycle call, pairing handles with whether creation ran. -/
structure Ensured (α : Type) where
  /-- Bound handles for the created or reused object. -/
  value : α
  /-- Whether the object was newly created or already present. -/
  status : EnsureStatus
deriving Repr

/-- Create a detached session and return bound session, window and pane handles. -/
def createSession (c : Connection) (opts : SessionOptions) (request : RequestOptions := {}) :
    TmuxIO CreatedSession := do
  let b ← budget request
  let cmd ← TmuxIO.ofExcept (Command.newSession opts)
  let ids ← submit c b cmd
  return bindSession c ids

/-- Ensure a session with {name}`SessionOptions.name` exists, returning bound session, window and
pane handles with whether it was created or reused. Prefers the active pane of the reused window
(falling back to its first pane). Fails with {name}`Error.selection` if multiple sessions share the
name or the matching session has no windows or panes. -/
def ensureSession (c : Connection) (opts : SessionOptions) (options : RequestOptions := {}) :
    TmuxIO (Ensured CreatedSession) := do
  let b ← budget options
  let snap ← complete c b
  let found := snap.sessions.filter (·.name == opts.name)
  match ← found.oneIO?.toBaseIO with
  | .ok (some s) =>
    let sRef ← c.sessionRef snap s.id
    let links := snap.windowLinksIn s.id
    let firstLink ← match (links.filter (·.active)).first? <|> links.first? with
      | some l => pure l
      | none => throw (.selection .empty)
    let wRef ← c.windowRef snap firstLink.windowId
    let panes := snap.panesIn firstLink.windowId
    let pane ← match (panes.filter (·.active)).first? <|> panes.first? with
      | some p => pure p
      | none => throw (.selection .empty)
    let pRef ← c.paneRef snap pane.id
    return ⟨⟨sRef, wRef, pRef⟩, .reused⟩
  | .ok none =>
    let cmd ← TmuxIO.ofExcept (Command.newSession opts)
    let ids ← submit c b cmd
    return ⟨bindSession c ids, .created⟩
  | .error e => throw e

/-- Ensure a window named {name}`name` exists inside {name}`session`, returning bound window and
initial or active pane handles with whether it was created or reused. -/
def ensureWindow (c : Connection) (session : SessionRef) (name : String)
    (opts : WindowOptions := {}) (options : RequestOptions := {}) :
    TmuxIO (Ensured CreatedWindow) := do
  let b ← budget options
  checkRef c session
  let snap ← complete c b
  let links := snap.windowLinksIn session.id
  let matchingWindows := snap.windows.filter fun w =>
    w.name == name && links.any (·.windowId == w.id)
  match ← matchingWindows.oneIO?.toBaseIO with
  | .ok (some w) =>
    let wRef ← c.windowRef snap w.id
    let panes := snap.panesIn w.id
    let p ← match (panes.filter (·.active)).first? <|> panes.first? with
      | some p => pure p
      | none => throw (.selection .empty)
    let pRef ← c.paneRef snap p.id
    return ⟨⟨wRef, pRef⟩, .reused⟩
  | .ok none =>
    let cmd ← TmuxIO.ofExcept (Command.newWindow session.id { opts with name := some name })
    let ids ← submit c b cmd (some session.id.render)
    return ⟨bindWindow c ids, .created⟩
  | .error e => throw e

/-- Execute a typed {name}`Command` directly on this connection. -/
def run (c : Connection) {α : Type} (cmd : Command α) (request : RequestOptions := {}) :
    TmuxIO α := do
  submit c (← budget request) cmd

/-- Evaluate a relation-free predicate on a single row without reading other tables. -/
private def matchPaneLocal (pane : Pane) : PanePred → Option Bool
  | .atom (.textEq f v) => some (f.read pane == v)
  | .atom (.textPrefix f v) => some ((f.read pane).startsWith v)
  | .atom (.textContains f v) => some (hasSubstring (f.read pane) v)
  | .atom (.natAtLeast f n) => some (decide (f.read pane ≥ n))
  | .atom (.natAtMost f n) => some (decide (f.read pane ≤ n))
  | .atom (.boolIs f v) => some (f.read pane == v)
  | .atom (.windowId id) => some (pane.windowId == id)
  | .atom _ => none
  | .both a b => return (← matchPaneLocal pane a) && (← matchPaneLocal pane b)
  | .either a b => return (← matchPaneLocal pane a) || (← matchPaneLocal pane b)
  | .negate a => return !(← matchPaneLocal pane a)

/-- Evaluate a relation-free session predicate on one row. -/
private def matchSessionLocal (session : Session) : SessionPred → Option Bool
  | .atom (.nameEq v) => some (session.name == v)
  | .atom (.namePrefix v) => some (session.name.startsWith v)
  | .atom (.nameContains v) => some (hasSubstring session.name v)
  | .atom _ => none
  | .both a b => return (← matchSessionLocal session a) && (← matchSessionLocal session b)
  | .either a b => return (← matchSessionLocal session a) || (← matchSessionLocal session b)
  | .negate a => return !(← matchSessionLocal session a)

/-- Evaluate a relation-free window predicate on one row. -/
private def matchWindowLocal (window : Window) : WindowPred → Option Bool
  | .atom (.textEq f v) => some (f.read window == v)
  | .atom (.textPrefix f v) => some ((f.read window).startsWith v)
  | .atom (.textContains f v) => some (hasSubstring (f.read window) v)
  | .atom (.natAtLeast f n) => some (decide (f.read window ≥ n))
  | .atom (.natAtMost f n) => some (decide (f.read window ≤ n))
  | .atom _ => none
  | .both a b => return (← matchWindowLocal window a) && (← matchWindowLocal window b)
  | .either a b => return (← matchWindowLocal window a) || (← matchWindowLocal window b)
  | .negate a => return !(← matchWindowLocal window a)

/-- Evaluate a relation-free client predicate on one row. -/
private def matchClientLocal (client : AttachedClient) : ClientPred → Option Bool
  | .atom (.nameEq v) => some (client.name == v)
  | .atom (.namePrefix v) => some (client.name.startsWith v)
  | .atom (.nameContains v) => some (hasSubstring client.name v)
  | .atom _ => none
  | .both a b => return (← matchClientLocal client a) && (← matchClientLocal client b)
  | .either a b => return (← matchClientLocal client a) || (← matchClientLocal client b)
  | .negate a => return !(← matchClientLocal client a)

/-- Run a single-table deduplicated listing query when no cross-entity relations are needed. -/
private def queryNarrow (c : Connection) (b : Budget) : {α : Type} → Query α → TmuxIO (Array α)
  | _, .panes p => do
    let raw := (← listing c b Format.panes).map PaneOccurrence.pane
    let table ← TmuxIO.ofExcept (Internal.Table.normalize Pane.id raw)
    return table.rows.filter fun row => (matchPaneLocal row p).getD false
  | _, .sessions p => do
    let raw ← listing c b Format.sessions
    let table ← TmuxIO.ofExcept (Internal.Table.normalize Session.id raw)
    if table.rows.size != raw.size then throw (.observation "duplicate session")
    return table.rows.filter fun row => (matchSessionLocal row p).getD false
  | _, .windows p => do
    let raw := (← listing c b Format.windows).map Prod.snd
    let table ← TmuxIO.ofExcept (Internal.Table.normalize Window.id raw)
    return table.rows.filter fun row => (matchWindowLocal row p).getD false
  | _, .clients p => do
    let rows ← listing c b Format.clients
    return rows.filter fun row => (matchClientLocal row p).getD false

/--
Run a relation-free query using a single entity listing, deduplicating physical panes and
windows (and rejecting conflicting duplicate rows) to match {name}`Connection.fetch` order
and uniqueness. Falls back to {name}`Connection.fetch` when the predicate inspects
cross-entity relations.
-/
def queryRows (c : Connection) {α : Type} (query : Query α) (request : RequestOptions := {}) :
    TmuxIO (Array α) := do
  let b ← budget request
  TmuxIO.ofExcept query.validate
  if query.needsRelations then
    let rows := query.evaluate (← complete c b)
    b.check "query" .response
    return rows.toArray
  queryNarrow c b query

/-- Link a physical window into an unused session slot without selecting it. -/
def linkWindow (c : Connection) (window : WindowRef) (session : SessionRef) (index : Nat)
    (request : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget request
  checkRef c window
  checkRef c session
  let _ ← execute c b #[#["link-window", "-d", "-s", window.id.render,
    "-t", s!"{session.id}:{index}"]] true (some window.id.render) (some session.id.render)

/--
Send one literal title change using a {name}`PaneRef`. Empty titles on 3.7 and
backslashes from 3.7 are refused because those daemons change the supplied value.

The original observation stays unchanged. Read another {name}`Connection.snapshot`
to verify the effect after a lost reply. A removed pane yields {name}`Error.stale`.
-/
def setPaneTitle (c : Connection) (pane : PaneRef) (title : String)
    (request : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget request
  checkRef c pane
  submit c b (← TmuxIO.ofExcept (Command.setPaneTitle pane.id title)) (some pane.id.render)

/-- Remove a pane from its window, including every linked appearance. -/
def killPane (c : Connection) (pane : PaneRef) (request : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget request
  checkRef c pane
  let _ ← execute c b #[#["kill-pane", "-t", pane.id.render]] true (some pane.id.render)

end Tmux.Connection

namespace Tmux

/-- Run a reusable request against a connection. Each invocation reads a new snapshot. -/
def Query.fetch (query : Query α) (c : Connection) (request : RequestOptions := {}) :
    TmuxIO (Selection α) := c.fetch query request

/-- Run a query returning raw rows, using one deduplicated listing when no relations are needed. -/
def Query.fetchRows (query : Query α) (c : Connection) (request : RequestOptions := {}) :
    TmuxIO (Array α) := c.queryRows query request

end Tmux
