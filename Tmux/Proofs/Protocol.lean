module

public import Tmux.Protocol
import all Tmux.Protocol
public import Tmux.Proofs.Identity
import Std.Data.String.ToNat

/-! The incremental cursor and table reader use the byte representation under test.
These laws do not assume that a tmux printer preserves the bytes it measured. -/

namespace Tmux.Protocol

/-- Any split in a field, including its length or trailing comma, preserves the final state. -/
public theorem Cursor.feed_append (limit : Nat) (s : Cursor) (a b : List UInt8) :
    s.feed limit (a ++ b) = (s.feed limit a).feed limit b := by
  simp [Cursor.feed]

/-- Splitting a table at any byte preserves errors, offsets, completed rows and pending state. -/
public theorem feed_append (names : Array String) (limits : Bounds)
    (s : Except DecodeError Reader) (a b : ByteArray) :
    feed names limits s (a ++ b) = feed names limits (feed names limits s a) b := by
  simp [feed]

/-- Every finite chunking has the same result as one call on the concatenation. -/
public theorem feed_chunks (names : Array String) (limits : Bounds)
    (s : Except DecodeError Reader) (chunks : List ByteArray) :
    chunks.foldl (feed names limits) s = feed names limits s (chunks.foldr (· ++ ·) .empty) := by
  induction chunks generalizing s with
  | nil => simp [feed]
  | cons chunk rest ih => simp only [List.foldl_cons, List.foldr_cons, feed_append, ih]

/-- The ten emitted ASCII codes satisfy the actual byte comparison and conversion. -/
private theorem digit {d : Nat} (h : d < 10) :
    let b := d.digitChar.toUInt8
    b ≠ 58 ∧ 48 ≤ b ∧ b ≤ 57 ∧ Char.ofNat b.toNat = d.digitChar := by
  have val : d.digitChar.toUInt8.toNat = d.digitChar.toNat := by
    rw [Char.toUInt8, UInt32.toNat_toUInt8]
    exact Nat.mod_eq_of_lt (by
      change d.digitChar.toNat < 256
      rw [Nat.toNat_digitChar_of_lt_ten h]
      omega)
  have := Nat.toNat_digitChar_of_lt_ten h
  simp only [Ne, ← UInt8.toNat_inj, UInt8.le_iff_toNat_le, val, Char.ofNat_toNat,
    UInt8.toNat_ofNat, and_true]
  omega

/-- Reading one additional digit is allowed only within the length and leading-zero rules. -/
private theorem addDigit (limit : Nat) (s : String) (short : s.utf8ByteSize < 20)
    (canonical : s ≠ "0") {d : Nat} (h : d < 10) :
    Cursor.step limit (.header s) d.digitChar.toUInt8 = .header (s.push d.digitChar) := by
  obtain ⟨ne, lo, hi, code⟩ := digit h
  simp [Cursor.step, ne, lo, hi, code, short, canonical]

/-- Feeding a canonical length reaches the complete decimal prefix without consuming a colon. -/
private theorem digits (limit n : Nat) (bound : n < 10 ^ 20) :
    Cursor.feed limit (.header "") (n.repr.toList.map Char.toUInt8) = .header n.repr := by
  by_cases h : n < 10
  · rw [Nat.repr_of_lt h]
    simpa [Cursor.feed] using addDigit limit "" (by decide) (by decide) h
  · have small : n / 10 < 10 ^ 19 := by omega
    have short : (n / 10).repr.utf8ByteSize < 20 := by
      have size := decimal_bytes (n / 10)
      rw [Nat.toString_eq_repr] at size
      have := (Nat.length_repr_le_iff (k := 19) (by decide)).mpr small
      omega
    have nonzero : (n / 10).repr ≠ "0" := by
      intro eq
      have zero : Nat.repr 0 = "0" := by
        rw [Nat.repr_of_lt (by decide), Nat.digitChar_eq_zero.mpr rfl]
        decide
      have same := Nat.repr_inj.mp (eq.trans zero.symm)
      omega
    rw [Nat.repr_of_ge (by omega), String.toList_append, String.toList_singleton,
      List.map_append, Cursor.feed_append, digits limit (n / 10) (by omega)]
    simpa [Cursor.feed] using addDigit limit _ short nonzero (Nat.mod_lt n (by decide))
termination_by n

/-- The payload is opaque while bytes remain, even when a byte looks like syntax. -/
private theorem payload (limit : Nat) (bytes acc : List UInt8) :
    Cursor.feed limit (.body bytes.length acc) bytes = .body 0 (bytes.reverse ++ acc) := by
  induction bytes generalizing acc with
  | nil => simp [Cursor.feed]
  | cons b bs ih =>
    change Cursor.feed limit (.body bs.length (b :: acc)) bs = _
    simpa using ih (b :: acc)

/-- A field before its terminating comma. -/
private def framed (bytes : List UInt8) : List UInt8 :=
  (toString bytes.length).toList.map Char.toUInt8 ++ [58] ++ bytes

/-- The decimal prefix and payload leave the reader expecting exactly one comma. -/
private theorem beforeComma {limit : Nat} (bytes : List UInt8) (fits : bytes.length ≤ limit)
    (short : bytes.length < 10 ^ 20) :
    Cursor.feed limit (.header "") (framed bytes) = .body 0 bytes.reverse := by
  have count := decimal?_toString fits short
  rw [Nat.toString_eq_repr] at count
  rw [framed, Nat.toString_eq_repr, Cursor.feed_append, Cursor.feed_append, digits limit _ short]
  have colon : Cursor.feed limit (.header bytes.length.repr) [58] = .body bytes.length [] := by
    simp [Cursor.feed, Cursor.step, count]
  rw [colon, payload, List.append_nil]

/-- Every bounded payload with a representable length round trips, including binary data. -/
public theorem Cursor.feed_encodeField {limit : Nat} (bytes : List UInt8)
    (fits : bytes.length ≤ limit) (short : bytes.length < 10 ^ 20) :
    Cursor.feed limit (.header "") (encodeField bytes) = .done bytes := by
  change Cursor.feed limit (.header "") (framed bytes ++ [44]) = _
  rw [Cursor.feed_append, beforeComma bytes fits short]
  simp [Cursor.feed, Cursor.step]

/-- A prefix followed by an unfinished body cannot already have failed or ended. -/
private theorem stillReading {s : Cursor} {limit : Nat} {input acc : List UInt8}
    (endState : Cursor.feed limit s input = .body 0 acc) :
    s ≠ .failed ∧ ∀ xs, s ≠ .done xs := by
  have failed (bs : List UInt8) : Cursor.feed limit .failed bs = .failed := by
    induction bs with
    | nil => rfl
    | cons b bs ih => exact ih
  constructor
  · intro h
    rw [h, failed] at endState
    contradiction
  · intro bytes h
    subst s
    cases input with
    | nil => contradiction
    | cons b bs =>
      change Cursor.feed limit .failed bs = _ at endState
      rw [failed] at endState
      contradiction

/-- While a field is incomplete the reader advances only its offset and cursor. -/
private theorem advanceOpen {names : Array String} {limits : Bounds} {s : Reader}
    {byte : UInt8} (room : s.offset < limits.bytes) (row : s.rows.size < limits.rows)
    (column : s.current.size < names.size)
    (live : Cursor.step limits.field s.cursor byte ≠ .failed ∧
      ∀ xs, Cursor.step limits.field s.cursor byte ≠ .done xs) :
    advance names limits (.ok s) byte =
      .ok { s with cursor := Cursor.step limits.field s.cursor byte, offset := s.offset + 1 } := by
  cases h : Cursor.step limits.field s.cursor byte with
  | failed => exact False.elim (live.1 h)
  | done xs => exact False.elim (live.2 xs h)
  | header _ | body _ _ =>
    simp [advance, bind, Except.bind, Nat.not_le.mpr room, Nat.not_le.mpr row,
      Nat.ne_of_lt column, h]
    rfl

/-- A field prefix accepted by the cursor has the same decoded bytes inside a larger table. -/
private theorem prefixBody {names : Array String} {limits : Bounds} {s : Reader}
    {input acc : List UInt8} (room : s.offset + input.length ≤ limits.bytes)
    (row : s.rows.size < limits.rows) (column : s.current.size < names.size)
    (done : Cursor.feed limits.field s.cursor input = .body 0 acc) :
    input.foldl (advance names limits) (.ok s) =
      .ok { s with cursor := .body 0 acc, offset := s.offset + input.length } := by
  induction input generalizing s with
  | nil =>
    change s.cursor = _ at done
    rw [← done]
    simp
  | cons b rest ih =>
    change Cursor.feed limits.field (Cursor.step limits.field s.cursor b) rest = _ at done
    simp only [List.length_cons] at room
    rw [List.foldl_cons, advanceOpen (by omega) row column (stillReading done)]
    rw [ih (s := { s with cursor := Cursor.step limits.field s.cursor b, offset := s.offset + 1 })
      (by dsimp; omega) row column done]
    simp
    omega

/-- Wire positions count both the decimal prefix and its colon before the payload. -/
@[expose] public def expectedCell (offset : Nat) (bytes : List UInt8) : Cell :=
  ⟨offset + (toString bytes.length).length + 1, ⟨bytes.toArray⟩⟩

/-- Payloads and absolute positions for an ordered row beginning at a given offset. -/
@[expose] public def expectedCells (offset : Nat) : List (List UInt8) → List Cell
  | [] => []
  | bytes :: tail =>
    expectedCell offset bytes :: expectedCells (offset + (encodeField bytes).length) tail

/-- A single field advances the input offset and appends exactly one unframed cell. -/
private theorem fieldStep {names : Array String} {limits : Bounds} {s : Reader}
    (bytes : List UInt8) (fits : bytes.length ≤ limits.field) (short : bytes.length < 10 ^ 20)
    (room : s.offset + (encodeField bytes).length ≤ limits.bytes)
    (row : s.rows.size < limits.rows) (column : s.current.size < names.size)
    (start : s.cursor = .header "") :
    (encodeField bytes).foldl (advance names limits) (.ok s) =
      .ok { s with
        offset := s.offset + (encodeField bytes).length
        current := s.current.push (expectedCell s.offset bytes) } := by
  have done := beforeComma bytes fits short
  rw [← start] at done
  change s.offset + (framed bytes ++ [44]).length ≤ limits.bytes at room
  simp only [List.length_append, List.length_cons, List.length_nil] at room
  change (framed bytes ++ [44]).foldl _ _ = _
  rw [List.foldl_append, prefixBody (by omega) row column done]
  have last : s.offset + (framed bytes).length < limits.bytes := by omega
  simp only [List.foldl_cons, List.foldl_nil, advance, bind, Except.bind]
  simp [Nat.not_le.mpr last, Nat.not_le.mpr row, Nat.ne_of_lt column, Cursor.step,
    pure, Except.pure, start]
  simp [framed, encodeField, expectedCell, Nat.repr_eq_ofList_toDigits]
  constructor
  · omega
  · congr 2
    omega

/-- Concatenating the bounded fields preserves their order and their absolute offsets. -/
private theorem fieldsStep {names : Array String} {limits : Bounds} {s : Reader}
    (values : List (List UInt8))
    (fits : ∀ bytes ∈ values, bytes.length ≤ limits.field ∧ bytes.length < 10 ^ 20)
    (room : s.offset + (values.flatMap encodeField).length ≤ limits.bytes)
    (row : s.rows.size < limits.rows) (width : s.current.size + values.length = names.size)
    (start : s.cursor = .header "") :
    (values.flatMap encodeField).foldl (advance names limits) (.ok s) =
      .ok { s with
        offset := s.offset + (values.flatMap encodeField).length
        current := s.current ++ (expectedCells s.offset values).toArray } := by
  induction values generalizing s with
  | nil => simp [expectedCells]
  | cons x xs ih =>
    obtain ⟨fitsX, fitsRest⟩ := List.forall_mem_cons.mp fits
    simp only [List.flatMap_cons, List.length_append] at room
    simp only [List.length_cons] at width
    let next := { s with
      offset := s.offset + (encodeField x).length
      current := s.current.push (expectedCell s.offset x) }
    have following := ih (s := next) fitsRest (by dsimp [next]; omega)
      row (by simp [next]; omega) start
    rw [List.flatMap_cons, List.foldl_append,
      fieldStep x fitsX.1 fitsX.2 (by omega) row (by omega) start, following]
    simp [next, expectedCells, Nat.add_assoc]

/-- The final LF closes one complete record with exactly the declared column count. -/
private theorem finalLF {names : Array String} {limits : Bounds} {offset : Nat}
    {cells : Array Cell} (width : cells.size = names.size) (nonempty : 0 < names.size)
    (room : offset < limits.bytes) (rows : 0 < limits.rows) :
    advance names limits (.ok { offset, current := cells }) 10 =
      .ok { offset := offset + 1, rows := #[cells] } := by
  have h : names ≠ #[] := by intro h; simp [h] at nonempty
  simp [advance, bind, Except.bind, width, h, Nat.not_le.mpr room, Nat.not_le.mpr rows]
  rfl

/-- Every field contributes exactly one cell, including empty fields. -/
private theorem cellCount (offset : Nat) (values : List (List UInt8)) :
    (expectedCells offset values).length = values.length := by
  induction values generalizing offset with
  | nil => rfl
  | cons x xs ih => simp [expectedCells, ih]

/--
Decoding a complete, nonempty row with the declared width recovers every field and byte offset.
The length prefix has at most 20 digits and the bounds admit one row, the whole wire record
and each payload. No hypothesis restricts payload bytes to text.
-/
public theorem decode_encodeRow {names : Array String} {limits : Bounds}
    (values : List (List UInt8))
    (fits : ∀ bytes ∈ values, bytes.length ≤ limits.field ∧ bytes.length < 10 ^ 20)
    (room : (encodeRow values).length ≤ limits.bytes)
    (nonempty : 0 < names.size) (width : values.length = names.size) (rows : 0 < limits.rows) :
    decode names ⟨(encodeRow values).toArray⟩ limits =
      .ok #[(expectedCells 0 values).toArray] := by
  have space : (values.flatMap encodeField).length < limits.bytes := by
    rw [Nat.lt_iff_add_one_le]
    simpa [encodeRow] using room
  have fields := fieldsStep (names := names) (s := {}) values fits
    (by dsimp; omega) rows (by simpa) rfl
  have count : (expectedCells 0 values).toArray.size = names.size := by
    simp [cellCount, width]
  simp only [decode, feed, List.foldl_toArray, encodeRow, List.foldl_append, fields]
  simp only [Nat.zero_add, Array.empty_append, List.foldl_cons, List.foldl_nil]
  rw [finalLF count nonempty space rows]
  have h : names ≠ #[] := by intro h; simp [h] at nonempty
  simp [finish, bind, Except.bind, h, pure, Except.pure]

end Tmux.Protocol
