module

public import Tmux.Protocol
public import Tmux.Support

/-! A field's token and decoder travel together. The type index excludes other listing contexts. -/

public section
namespace Tmux.Format

/-- The native command that supplies a row. -/
inductive Source where
  /-- All sessions. -/
  | sessions
  /-- Window placements across all sessions. -/
  | windows
  /-- Pane appearances across all sessions. -/
  | panes
  /-- Actual clients known to the server. -/
  | clients
deriving Repr, DecidableEq

/--
A sequence of reviewed stable fields. Combine compatible schemas with {lit}`<$>` and {lit}`<*>`.
-/
structure Schema (source : Source) (α : Type) where
  /-- Restricts the counted codec to fields with repeatable native expansions. -/
  private mk ::
  /-- Required native field names in wire order. -/
  fields : Array String
  /-- Checks field availability before tmux can turn an unknown field into an empty string. -/
  private available : Version → Except Error Unit
  /-- Read one row at the given column, using the row number for diagnostics. -/
  private read : Nat → Array Protocol.Cell → Nat → Except Error α

variable {k : Source} {α β : Type}

/-- Transform decoded rows without changing the requested fields. -/
def mapped (f : α → β) (s : Schema k α) : Schema k β :=
  ⟨s.fields, s.available, fun i row j => f <$> s.read i row j⟩

/-- Combine two decoders in the same native context. -/
def combine (f : Schema k (α → β)) (next : Unit → Schema k α) : Schema k β :=
  let arg := next ()
  let check := fun v => f.available v *> arg.available v
  ⟨f.fields ++ arg.fields, check, fun i row j => do
    let fn ← f.read i row j
    return fn (← arg.read i row (j + f.fields.size))⟩

/-- Lift a constant value into a zero-column schema without invoking a printer. -/
def constant (x : α) : Schema k α :=
  ⟨#[], fun _ => .ok (), fun _ _ _ => .ok x⟩

/-- Project each decoded row without changing the native FORMAT. -/
instance : Functor (Schema k) where
  map := mapped

/-- Lift a constant value into a zero-column schema for {lit}`Applicative` composition. -/
instance : Pure (Schema k) where
  pure := constant

/-- Concatenate compatible FORMAT fields and advance by the first decoder's exact column count. -/
instance : Seq (Schema k) where
  seq := combine

/-- Enable {lit}`pure` and {lit}`<*>` composition across compatible schemas. -/
instance : Applicative (Schema k) where

/-- Checks every required field on the qualified daemon, including nested projections. -/
def Schema.validate (s : Schema k α) (version : Version) : Except Error Unit := do
  if s.fields.isEmpty then throw (.invalid "empty format schema")
  version.qualify
  s.available version

/-- Render a byte-counted FORMAT for repeatable metadata. -/
def Schema.render (s : Schema k α) : String :=
  String.join (s.fields.toList.map fun t => "#{n:" ++ t ++ "}:#{" ++ t ++ "},")

/-- Parse complete rows with the same field order that generated the FORMAT. -/
def Schema.decode (s : Schema k α) (bytes : ByteArray) (bounds : Protocol.Bounds := {}) :
    Except Error (Array α) := do
  let rows ← (Protocol.decode s.fields bytes bounds).mapError Error.decode
  let mut values := #[]
  for row in rows do
    values := values.push (← s.read values.size row 0)
  return values

/-- The native argv for this listing, excluding executable and connection flags. -/
def Schema.command (s : Schema k α) : Array String :=
  let args := match k with
    | .sessions => #["list-sessions"]
    | .windows => #["list-windows", "-a"]
    | .panes => #["list-panes", "-a"]
    | .clients => #["list-clients"]
  args ++ #["-F", s.render]

/-- Tie a native field name to its accepted values and report the payload offset on failure. -/
private def field (token expected : String) (parse : String → Option α)
    (available : Version → Except Error Unit := fun _ => .ok ()) : Schema k α :=
  ⟨#[token], available, fun row cells i => do
    let some cell := cells[i]? | throw (.protocol "schema underflow")
    let failure := Error.decode { field := token, offset := cell.offset, expected, row }
    let some text := String.fromUTF8? cell.bytes | throw failure
    let some value := parse text | throw failure
    return value⟩

/-- Reject empty values and spellings other than tmux's exact flag digits. -/
private def boolean (token : String)
    (available : Version → Except Error Unit := fun _ => .ok ()) : Schema k Bool :=
  field token "0 or 1" (fun s =>
    match s with
    | "1" => some true
    | "0" => some false
    | _ => none) available

/-- Keep unavailable numeric fields distinct from an observed zero. -/
private def number (token : String) : Schema k Nat :=
  field token "canonical unsigned decimal" (fun s => decimal? s)

/-- Require the field's expected session, window or pane sigil. -/
private def target (kind : Kind) (token : String) : Schema k (Id kind) :=
  field token "canonical target ID" (Id.parse? kind)

/-- Read the same session-relative slot from both window and pane listings. -/
private def link : Schema k WindowLink :=
  WindowLink.mk <$> target .session "session_id" <*> target .window "window_id" <*>
    number "window_index" <*> boolean "window_active"

/-- Session identity and name. -/
def sessions : Schema .sessions Session :=
  Session.mk <$> target .session "session_id" <*> field "session_name" "UTF-8" some

/-- Observed window and its session-specific placement. -/
def windows : Schema .windows (WindowLink × Window) :=
  (fun l name width height => (l, Window.mk l.windowId name width height)) <$>
    link <*> field "window_name" "UTF-8" some <*> number "window_width" <*> number "window_height"

/-- Unique identity within a daemon, as seen by {lit}`list-panes`. -/
def paneId : Schema .panes PaneId := target .pane "pane_id"

/-- Pane title, including an empty title. -/
def paneTitle : Schema .panes String := field "pane_title" "UTF-8" some

/-- Width as a nonnegative cell count. -/
def paneWidth : Schema .panes Nat := number "pane_width"

/-- Whether the pane is active in its window. -/
def paneActive : Schema .panes Bool := boolean "pane_active"

/-- Every pane appearance, including its full link context. -/
def panes : Schema .panes PaneOccurrence :=
  (fun l id title width height active dead =>
    PaneOccurrence.mk l ⟨id, l.windowId, title, width, height, active, dead⟩) <$>
    link <*> paneId <*> paneTitle <*> paneWidth <*> number "pane_height" <*>
    paneActive <*> boolean "pane_dead"

/-- The stored layout paired with the window that supplied it. -/
def windowLayout : Schema .panes (WindowId × String) :=
  Prod.mk <$> target .window "window_id" <*> field "window_layout" "layout text" some

/-- Modal state is an independent flag, available from 3.8. -/
def paneModal : Schema .panes (PaneId × Bool) :=
  Prod.mk <$> paneId <*> boolean "pane_modal_flag" Internal.requireModal

/-- Client evidence with genuine absence for an unattached session. -/
def clients : Schema .clients AttachedClient :=
  AttachedClient.mk <$> field "client_name" "UTF-8" some <*> number "client_pid" <*>
    field "session_id" "session ID or empty" (fun s =>
      if s.isEmpty then some none else some <$> Id.parse? .session s)

end Tmux.Format
