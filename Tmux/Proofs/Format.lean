module

public import Tmux.Format
public import Tmux.Proofs.Protocol
import all Tmux.Format
import all Tmux.Proofs.Protocol

/-! The checked rows describe the text a native printer must supply. A change in field
order, a missing decoder or advancing the second decoder by the wrong width breaks these laws. -/

namespace Tmux.Format
open Tmux.Protocol

variable {k : Source} {α β : Type}

/-- Exact UTF-8 payloads of a modeled FORMAT row before framing. -/
@[expose] public def payloads (values : List String) : List (List UInt8) :=
  values.map (·.toUTF8.data.toList)

/-- Bytes of the modeled printer, including its one final LF. -/
@[expose] public def wireRow (values : List String) : ByteArray :=
  ⟨(encodeRow (payloads values)).toArray⟩

/-- The decoder must accept the entire row, each length prefix and each field. -/
@[expose] public def Fits (values : List String) (limits : Bounds) : Prop :=
  (∀ b ∈ payloads values, b.length ≤ limits.field ∧ b.length < 10 ^ 20) ∧
    (encodeRow (payloads values)).length ≤ limits.bytes ∧ 0 < limits.rows

/--
A schema recognizes these textual columns with the same meaning at every row and starting
offset. Extra columns before or after the projection must leave the result unchanged.
-/
public def Schema.Represents (s : Schema k α) (fields : List String) (value : α) : Prop :=
  s.fields.size = fields.length ∧
    ∀ (row offset : Nat) (before after : List Cell),
      s.read row (before ++ expectedCells offset (payloads fields) ++ after).toArray before.length =
        .ok value

/-- Framed cells after a projection start at its final wire offset. -/
private theorem cells_append (offset : Nat) (xs ys : List (List UInt8)) :
    expectedCells offset (xs ++ ys) =
      expectedCells offset xs ++ expectedCells (offset + (xs.flatMap encodeField).length) ys := by
  induction xs generalizing offset with
  | nil => simp [expectedCells]
  | cons x xs ih => simp [expectedCells, ih, Nat.add_assoc]

/-- Mapping an existing schema changes only its result. -/
public theorem Schema.Represents.map {s : Schema k α} {xs : List String} {value : α}
    (h : s.Represents xs value) (f : α → β) : (f <$> s).Represents xs (f value) := by
  refine ⟨h.1, ?_⟩
  intro row offset before after
  change (f <$> s.read row _ _) = _
  rw [h.2]
  rfl

/-- Composing projections advances by the first projection's precise column count. -/
public theorem Schema.Represents.seq {s : Schema k (α → β)} {xs : List String} {f : α → β}
    {t : Schema k α} {ys : List String} {value : α}
    (func : s.Represents xs f) (arg : t.Represents ys value) :
    (s <*> t).Represents (xs ++ ys) (f value) := by
  constructor
  · change (s.fields ++ t.fields).size = _
    simp [func.1, arg.1]
  intro row offset before after
  change (combine s (fun _ => t)).read _ _ _ = _
  let left := expectedCells offset (payloads xs)
  let address := offset + ((payloads xs).flatMap encodeField).length
  let right := expectedCells address (payloads ys)
  have h₁ := func.2 row offset before (right ++ after)
  have h₂ := arg.2 row address (before ++ left) after
  have width : (before ++ left).length = before.length + s.fields.size := by
    simp [left, cellCount, payloads, func.1]
  rw [width] at h₂
  have words : payloads (xs ++ ys) = payloads xs ++ payloads ys := by simp [payloads]
  simp only [combine, words, cells_append, List.append_assoc]
  simp only [left, right, address, List.append_assoc] at h₁ h₂
  rw [h₁, h₂]
  rfl

/-- A field decoded from its own UTF-8 bytes recovers the represented text exactly. -/
private theorem textRoundTrip (text : String) :
    String.fromUTF8? ⟨text.toByteArray.data⟩ = some text := by
  unfold String.fromUTF8?
  have valid : (ByteArray.mk text.toByteArray.data).IsValidUTF8 := text.isValidUTF8
  rw [dite_eq_left valid]
  rfl

/-- A reviewed scalar parser composes with the exact cursor and offset used in a table. -/
private theorem scalar {text : String} {v : α} (name expected : String)
    (parse : String → Option α) (ok : parse text = some v)
    (guarded : Version → Except Error Unit := fun _ => .ok ()) :
    (field (k := k) name expected parse guarded).Represents [text] v := by
  refine ⟨rfl, ?_⟩
  intro row offset before after
  simp [payloads, field, expectedCells, expectedCell, textRoundTrip, ok, pure, Except.pure]

/--
A single complete row represented by the composed schema round trips through the real byte
decoder. Field availability and stable printing remain separate native obligations.
-/
public theorem Schema.Represents.decode {s : Schema k α} {xs : List String} {a : α}
    {limits : Bounds} (represented : s.Represents xs a) (nonempty : xs ≠ [])
    (fits : Fits xs limits) : s.decode (wireRow xs) limits = .ok #[a] := by
  obtain ⟨lengths, room, rows⟩ := fits
  have width : (payloads xs).length = s.fields.size := by simp [payloads, represented.1]
  have positive : 0 < s.fields.size := by
    rw [represented.1]
    exact List.length_pos_iff.mpr nonempty
  have value := represented.2 0 0 [] []
  simp only [List.nil_append, List.append_nil, List.length_nil] at value
  unfold Schema.decode Schema.decodeRows wireRow
  rw [decode_encodeRow _ lengths room positive width rows]
  simp only [Except.mapError, bind, Except.bind]
  rw [← Array.forIn_toList]
  simp [List.forIn_cons, value, bind, Except.bind, pure, Except.pure]

/-- tmux's flag spelling is independent of Lean's printable Boolean representation. -/
@[expose] public def flag (b : Bool) : String := if b then "1" else "0"

/-- A UTF-8 field preserves the empty string as well as embedded control characters. -/
private theorem text (token value : String) :
    (field (k := k) token "UTF-8" some).Represents [value] value :=
  scalar token _ some rfl

/-- A flag column recovers both Boolean values. -/
private theorem bit (token : String) (value : Bool) :
    (boolean (k := k) token).Represents [flag value] value := by
  unfold boolean
  apply scalar
  cases value <;> decide

/-- A bounded native counter agrees with the canonical decimal parser. -/
private theorem numeric (token : String) (n : Nat) (fits : n ≤ 4294967295) :
    (number (k := k) token).Represents [toString n] n :=
  scalar token _ _ (decimal?_toString fits (by omega))

/-- The ID parser checks both the kind and the complete spelling. -/
private theorem identifier (token : String) {kind : Kind} (id : Id kind)
    (fits : id.value ≤ 4294967295) :
    (target (k := k) kind token).Represents [id.render] id :=
  scalar token _ _ (Id.parse?_render id fits)

/-- The four columns shared between the placement and pane listings. -/
@[expose] public def linkValues (l : WindowLink) : List String :=
  [l.sessionId.render, l.windowId.render, toString l.index, flag l.active]

/-- A window link uses the same column order in both schema contexts. -/
private theorem linkRep (l : WindowLink) (bound : l.sessionId.value ≤ 4294967295)
    (window : l.windowId.value ≤ 4294967295) (index : l.index ≤ 4294967295) :
    (link (k := k)).Represents (linkValues l) l :=
  ((((identifier "session_id" l.sessionId bound).map WindowLink.mk).seq
    (identifier "window_id" l.windowId window)).seq (numeric "window_index" l.index index)).seq
    (bit "window_active" l.active)

/-- A projected title round trips with no delimiter or line exclusions. -/
public theorem decode_paneTitle (title : String) {limits : Bounds} (fits : Fits [title] limits) :
    paneTitle.decode (wireRow [title]) limits = .ok #[title] :=
  (text (k := .panes) "pane_title" title).decode (by simp) fits

/-- Recover the nominal session and its exact name from one modeled listing row. -/
public theorem decode_sessions (s : Session) (id : s.id.value ≤ 4294967295)
    {limits : Bounds} (fits : Fits [s.id.render, s.name] limits) :
    sessions.decode (wireRow [s.id.render, s.name]) limits = .ok #[s] := by
  have h := (identifier (k := .sessions) "session_id" s.id id).map Session.mk
  exact (h.seq (text "session_name" s.name)).decode (by simp) fits

/-- Native window fields following the four placement columns. -/
@[expose] public def windowValues (l : WindowLink) (w : Window) : List String :=
  linkValues l ++ [w.name, toString w.width, toString w.height]

/-- A listing row recovers both the placement and its physical window. -/
public theorem decode_windows (l : WindowLink) (w : Window) (same : w.id = l.windowId)
    (session : l.sessionId.value ≤ 4294967295) (window : l.windowId.value ≤ 4294967295)
    (index : l.index ≤ 4294967295) (width : w.width ≤ 4294967295)
    (height : w.height ≤ 4294967295) {limits : Bounds}
    (fits : Fits (windowValues l w) limits) :
    windows.decode (wireRow (windowValues l w)) limits = .ok #[(l, w)] := by
  have base := (linkRep (k := .windows) l session window index).map
    (fun link name x y => (link, Window.mk link.windowId name x y))
  have name := base.seq (text "window_name" w.name)
  have dimensions := (name.seq (numeric "window_width" w.width width)).seq
    (numeric "window_height" w.height height)
  have row : windows.Represents (windowValues l w) (l, w) := by
    cases w
    simp only at same
    subst_vars
    exact dimensions
  exact row.decode (by simp [windowValues]) fits

/-- The pane's session context and physical values in the native listing's order. -/
@[expose] public def paneValues (l : WindowLink) (p : Pane) : List String :=
  linkValues l ++ [p.id.render, p.title, toString p.width, toString p.height,
    flag p.active, flag p.dead]

/-- One full contextual pane row recovers its parent, ID, title, dimensions and both flags. -/
public theorem decode_panes (l : WindowLink) (p : Pane) (same : p.windowId = l.windowId)
    (session : l.sessionId.value ≤ 4294967295) (window : l.windowId.value ≤ 4294967295)
    (index : l.index ≤ 4294967295) (pane : p.id.value ≤ 4294967295)
    (width : p.width ≤ 4294967295) (height : p.height ≤ 4294967295)
    {limits : Bounds} (fits : Fits (paneValues l p) limits) :
    panes.decode (wireRow (paneValues l p)) limits = .ok #[⟨l, p⟩] := by
  have base := (linkRep (k := .panes) l session window index).map
    (fun link id title x y active dead =>
      PaneOccurrence.mk link ⟨id, link.windowId, title, x, y, active, dead⟩)
  have named := (base.seq (identifier "pane_id" p.id pane)).seq (text "pane_title" p.title)
  have sized := (named.seq (numeric "pane_width" p.width width)).seq
    (numeric "pane_height" p.height height)
  have full := (sized.seq (bit "pane_active" p.active)).seq (bit "pane_dead" p.dead)
  have row : panes.Represents (paneValues l p) ⟨l, p⟩ := by
    cases p
    simp only at same
    subst_vars
    exact full
  exact row.decode (by simp [paneValues]) fits

/-- The empty session column is reserved for an unattached client. -/
@[expose] public def clientValues (c : AttachedClient) : List String :=
  [c.name, toString c.pid, (c.sessionId.map Id.render).getD ""]

/-- Attached and unattached clients retain their exact optional relationship. -/
public theorem decode_clients (c : AttachedClient) (pid : c.pid ≤ 4294967295)
    (bound : ∀ id, c.sessionId = some id → id.value ≤ 4294967295)
    {limits : Bounds} (fits : Fits (clientValues c) limits) :
    clients.decode (wireRow (clientValues c)) limits = .ok #[c] := by
  have initial := ((text (k := .clients) "client_name" c.name).map AttachedClient.mk).seq
    (numeric "client_pid" c.pid pid)
  let parse := fun s : String =>
    if s.isEmpty then some none else some <$> Id.parse? .session s
  let cell := (c.sessionId.map Id.render).getD ""
  have ok : parse cell = some c.sessionId := by
    unfold cell parse
    cases h : c.sessionId with
    | none => rfl
    | some id =>
      have nonempty : id.render ≠ "" := by
        intro bad
        have := congrArg String.toList bad
        simp [Id.render] at this
      simp [nonempty, Id.parse?_render id (bound id h)]
  have row : clients.Represents (clientValues c) c :=
    initial.seq (scalar "session_id" "session ID or empty" parse ok)
  exact row.decode (by simp [clientValues]) fits

/-- Any validated custom text field composes identically to a built-in string field. -/
public theorem Schema.Represents.stringField (f : FieldName) (value : String) :
    (Format.stringField (k := k) f).Represents [value] value :=
  text f.value value

/-- Any validated custom numeric field composes identically to a built-in decimal field. -/
public theorem Schema.Represents.natField (f : FieldName) (n : Nat) (fits : n ≤ 4294967295) :
    (Format.natField (k := k) f).Represents [toString n] n :=
  numeric f.value n fits

/-- Any validated custom Boolean field composes identically to a built-in flag field. -/
public theorem Schema.Represents.boolField (f : FieldName) (value : Bool) :
    (Format.boolField (k := k) f).Represents [flag value] value :=
  bit f.value value

/-- Decodes one row requested via {name}`Format.stringField` verbatim. -/
public theorem decode_stringField (f : FieldName) (value : String) {limits : Bounds}
    (fits : Fits [value] limits) :
    (stringField (k := k) f).decode (wireRow [value]) limits = .ok #[value] :=
  (Schema.Represents.stringField f value).decode (by simp) fits

/-- Decodes one row requested via {name}`Format.natField` verbatim within 32-bit bounds. -/
public theorem decode_natField (f : FieldName) (n : Nat) (h : n ≤ 4294967295) {limits : Bounds}
    (fits : Fits [toString n] limits) :
    (natField (k := k) f).decode (wireRow [toString n]) limits = .ok #[n] :=
  (Schema.Represents.natField f n h).decode (by simp) fits

/-- Decodes one row requested via {name}`Format.boolField` verbatim. -/
public theorem decode_boolField (f : FieldName) (value : Bool) {limits : Bounds}
    (fits : Fits [flag value] limits) :
    (boolField (k := k) f).decode (wireRow [flag value]) limits = .ok #[value] :=
  (Schema.Represents.boolField f value).decode (by simp) fits

end Tmux.Format
