module

public import Tmux.Model

/-! Byte-counted stable metadata. Only the schema may decide when to decode text. -/

public section
namespace Tmux.Protocol

/-- Canonical decimal byte count, colon, bytes and comma. -/
@[expose] def encodeField (payload : List UInt8) : List UInt8 :=
  (toString payload.length).toList.map Char.toUInt8 ++ [58] ++ payload ++ [44]

/-- Join encoded fields and add the single printer LF. -/
@[expose] def encodeRow (values : List (List UInt8)) : List UInt8 :=
  values.flatMap encodeField ++ [10]

/-- An incremental decoder for a single field. -/
inductive Cursor where
  /-- Decimal digits before the colon. -/
  | header (digits : String)
  /-- Bytes remaining and accumulated payload bytes in wire order. Zero expects a comma. -/
  | body (remaining : Nat) (acc : ByteArray)
  /-- Completed payload. -/
  | done (bytes : ByteArray)
  /-- Invalid syntax. -/
  | failed
deriving DecidableEq

/-- Read one byte. A length limit applies before payload accumulation. -/
@[expose] def Cursor.step (limit : Nat) : Cursor → UInt8 → Cursor
  | .header digits, b =>
    if b == 58 then
      match decimal? digits limit with
      | some n => .body n (ByteArray.emptyWithCapacity (min n 4096))
      | none => .failed
    else if digits.utf8ByteSize < 20 && 48 ≤ b && b ≤ 57 && digits != "0" then
      .header (digits.push (Char.ofNat b.toNat))
    else .failed
  | .body (n+1) acc, b => .body n (acc.push b)
  | .body 0 acc, b => if b == 44 then .done acc else .failed
  | _, _ => .failed

/-- Feed bytes to the same state machine used in a table. -/
@[expose] def Cursor.feed (limit : Nat) (s : Cursor) (bs : List UInt8) : Cursor :=
  bs.foldl (step limit) s

/-- One complete field, including its position in the original input. -/
structure Cell where
  /-- Position of the first byte of the payload. -/
  offset : Nat
  /-- Field bytes without framing. -/
  bytes : ByteArray

/-- Limits enforced during frame decoding. -/
structure Bounds where
  /-- Largest accepted payload in bytes. -/
  field : Nat := 1024 * 1024
  /-- Total encoded bytes in one listing. -/
  bytes : Nat := 8 * 1024 * 1024
  /-- Maximum number of complete rows. -/
  rows : Nat := 100000

/-- Resumable table state. Do not split lines before decoding the field lengths. -/
structure Reader where
  /-- Next field or partial payload. -/
  cursor : Cursor := .header ""
  /-- Absolute wire offset. -/
  offset : Nat := 0
  /-- Completed fields of the current row. -/
  current : Array Cell := #[]
  /-- Rows that have consumed the printer's final LF. -/
  rows : Array (Array Cell) := #[]

/-- Diagnostic at the current reader position. -/
@[expose] def problem (names : Array String) (s : Reader) (expected : String) : DecodeError :=
  { row := s.rows.size, offset := s.offset, expected,
    field := names[s.current.size]?.getD "record" }

/-- One byte of an ordered schema. Error offsets are independent of input chunks. -/
@[expose] def advance (names : Array String) (limits : Bounds)
    (state : Except DecodeError Reader) (b : UInt8) : Except DecodeError Reader := do
  let s ← state
  if s.offset ≥ limits.bytes || s.rows.size ≥ limits.rows then
    throw (problem names s "input within configured bounds")
  let next := s.offset + 1
  if s.current.size == names.size then
    unless b == 10 && !names.isEmpty do throw (problem names s "record LF")
    return { offset := next, rows := s.rows.push s.current }
  match Cursor.step limits.field s.cursor b with
  | .failed => throw (problem names s "canonical length, exact payload and comma")
  | .done bytes =>
    let field : Cell := ⟨s.offset - bytes.size, bytes⟩
    return { s with cursor := .header "", offset := next, current := s.current.push field }
  | c => return { s with cursor := c, offset := next }

/-- Consume a byte array, retaining an incomplete row for the next call. -/
@[expose] def feed (names : Array String) (limits : Bounds)
    (state : Except DecodeError Reader) (chunk : ByteArray) : Except DecodeError Reader :=
  chunk.data.foldl (advance names limits) state

/-- Require the last record to end exactly at EOF. -/
def finish (names : Array String) (s : Reader) : Except DecodeError (Array (Array Cell)) := do
  if names.isEmpty || !s.current.isEmpty || s.cursor != .header "" then
    throw (problem names s "complete record")
  return s.rows

/-- Decode an entire listing, preserving raw fields and offsets. -/
def decode (columns : Array String) (input : ByteArray) (limits : Bounds := {}) :
    Except DecodeError (Array (Array Cell)) := do
  finish columns (← feed columns limits (.ok {}) input)

/-- Compare {lit}`pre` against {lit}`input` starting at {lit}`pos` without list allocation. -/
@[expose] def stripPrefixAt (pre input : ByteArray) (pos : Nat) : Bool :=
  if h : pos + pre.size ≤ input.size then
    let rec go (i : Nat) : Bool :=
      if hi : i < pre.size then
        if pre[i] == input[pos + i]'(by omega) then go (i + 1) else false
      else true
    termination_by pre.size - i
    go 0
  else false

/-- Advance across {lit}`input` from {lit}`pos` until {lit}`sentinel` appears at an exact row
boundary, without converting byte buffers to lists. -/
@[expose] def stepSectionAt (names : Array String) (limits : Bounds)
    (sentinel input : ByteArray) (pos : Nat) (state : Reader) :
    Except DecodeError (Array (Array Cell) × ByteArray) :=
  if h : pos < input.size then
    if !names.isEmpty && !sentinel.isEmpty &&
        state.current.isEmpty && state.cursor == .header "" &&
        stripPrefixAt sentinel input pos then
      .ok (state.rows, input.extract (pos + sentinel.size) input.size)
    else do
      let next ← advance names limits (.ok state) input[pos]
      stepSectionAt names limits sentinel input (pos + 1) next
  else
    .error (problem names state "section boundary")
termination_by input.size - pos

/-- Decode one section of framed records terminated at an exact row boundary by {lit}`sentinel`,
returning the parsed cells and the remaining trailing bytes after the sentinel. -/
def decodeUntil (columns : Array String) (sentinel input : ByteArray) (limits : Bounds := {}) :
    Except DecodeError (Array (Array Cell) × ByteArray) :=
  stepSectionAt columns limits sentinel input 0 {}

end Tmux.Protocol
