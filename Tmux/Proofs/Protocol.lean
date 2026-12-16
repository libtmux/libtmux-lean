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

/-- Stripping a matching prefix followed by any suffix recovers the exact suffix. -/
private theorem stripPrefix_append (pre rest : List UInt8) :
    stripPrefix pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons p ps ih => simp [stripPrefix, ih]

/-- Any {name}`Nat.repr` begins with an ASCII decimal digit (`48..57`). -/
private theorem head_repr_digit (n : Nat) :
    ∃ d rest, n.repr.toList.map Char.toUInt8 = d :: rest ∧ 48 ≤ d ∧ d ≤ 57 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · obtain ⟨_, lo, hi, _⟩ := digit h
      refine ⟨n.digitChar.toUInt8, [], ?_, lo, hi⟩
      simp [Nat.repr_of_lt h]
    · have lt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      obtain ⟨d, rest, eq, lo, hi⟩ := ih (n / 10) lt
      rw [Nat.repr_of_ge (by omega), String.toList_append, List.map_append, eq]
      exact ⟨d, rest ++ [(n % 10).digitChar.toUInt8], by simp, lo, hi⟩

/-- Stepping past the first byte when {lit}`current` is non-empty or the cursor is non-header. -/
private theorem stepSection_not_at_start {names : Array String} {limits : Bounds}
    {sentinel : List UInt8} {s next : Reader} {b : UInt8} {rest : List UInt8}
    (away : 0 < s.current.size ∨ s.cursor ≠ .header "")
    (adv : advance names limits (.ok s) b = .ok next) :
    stepSection names limits sentinel s (b :: rest) =
      stepSection names limits sentinel next rest := by
  have hempty : (!names.isEmpty && !sentinel.isEmpty &&
      s.current.isEmpty && s.cursor == .header "") = false := by
    rcases away with pos | hcur
    · simp [Array.isEmpty, Nat.ne_of_gt pos]
    · simp [hcur]
  rw [stepSection]
  simp only [hempty, Bool.false_eq_true, ↓reduceIte, adv, bind, Except.bind]

/-- One cursor transition can never recreate the empty header cursor. -/
private theorem Cursor.step_ne_empty_header (limit : Nat) (c : Cursor) (b : UInt8) :
    Cursor.step limit c b ≠ .header "" := by
  cases c with
  | header s =>
    simp only [Cursor.step]
    split
    · split <;> simp
    · split
      · intro h
        have eq : s.push (Char.ofNat b.toNat) = "" := Cursor.header.inj h
        have sz := congrArg String.utf8ByteSize eq
        have pos : 0 < (Char.ofNat b.toNat).utf8Size := Char.utf8Size_pos _
        rw [String.utf8ByteSize_push, String.utf8ByteSize_empty] at sz
        omega
      · simp
  | body rem acc =>
    cases rem with
    | zero => simp [Cursor.step]; split <;> simp
    | succ n => simp [Cursor.step]
  | done xs => simp [Cursor.step]
  | failed => simp [Cursor.step]

/-- Advancing {name}`stepSection` across a cursor-body prefix without leaving a row boundary. -/
private theorem stepSection_prefixBody {names : Array String} {limits : Bounds}
    {sentinel : List UInt8} {s : Reader} {input tail acc : List UInt8}
    (away : 0 < s.current.size ∨ s.cursor ≠ .header "")
    (room : s.offset + input.length ≤ limits.bytes)
    (row : s.rows.size < limits.rows) (column : s.current.size < names.size)
    (done : Cursor.feed limits.field s.cursor input = .body 0 acc) :
    stepSection names limits sentinel s (input ++ tail) =
      stepSection names limits sentinel
        { s with cursor := .body 0 acc, offset := s.offset + input.length } tail := by
  induction input generalizing s with
  | nil =>
    change s.cursor = _ at done
    rw [← done]
    simp
  | cons b rest ih =>
    change Cursor.feed limits.field (Cursor.step limits.field s.cursor b) rest = _ at done
    simp only [List.length_cons] at room
    have live := stillReading done
    have adv := advanceOpen (names := names) (limits := limits) (s := s) (byte := b)
      (by omega) row column live
    let next : Reader :=
      { s with cursor := Cursor.step limits.field s.cursor b, offset := s.offset + 1 }
    have nextAway : 0 < next.current.size ∨ next.cursor ≠ .header "" :=
      .inr (Cursor.step_ne_empty_header limits.field s.cursor b)
    rw [List.cons_append, stepSection_not_at_start away adv]
    rw [ih (s := next) nextAway (by dsimp [next]; omega) row column done]
    have hoff : s.offset + 1 + rest.length = s.offset + (rest.length + 1) := by omega
    dsimp [next]
    rw [hoff]

/-- Feeding one non-initial field ({lit}`0 < s.current.size`) never crosses a row boundary. -/
private theorem stepSection_field {names : Array String} {limits : Bounds}
    {sentinel : List UInt8} {s : Reader} (bytes tail : List UInt8)
    (fits : bytes.length ≤ limits.field) (short : bytes.length < 10 ^ 20)
    (room : s.offset + (encodeField bytes).length ≤ limits.bytes)
    (row : s.rows.size < limits.rows) (col : s.current.size < names.size)
    (pos : 0 < s.current.size) (start : s.cursor = .header "") :
    stepSection names limits sentinel s (encodeField bytes ++ tail) =
      stepSection names limits sentinel { s with
        offset := s.offset + (encodeField bytes).length
        current := s.current.push (expectedCell s.offset bytes) } tail := by
  have done := beforeComma bytes fits short
  rw [← start] at done
  change stepSection names limits sentinel s (framed bytes ++ [44] ++ tail) = _
  rw [List.append_assoc, List.cons_append, List.nil_append]
  have froom : s.offset + (framed bytes ++ [44]).length ≤ limits.bytes := room
  simp only [List.length_append, List.length_cons, List.length_nil] at froom
  rw [stepSection_prefixBody (.inl pos) (by omega) row col done]
  have hfr : (framed bytes).length =
      (Nat.toDigits 10 bytes.length).length + (bytes.length + 1) := by
    simp [framed, Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits]
  have hlast : ¬ limits.bytes ≤
      s.offset + ((Nat.toDigits 10 bytes.length).length + (bytes.length + 1)) := by
    simp only [encodeField, List.length_append, List.length_cons, List.length_nil,
      Nat.toString_eq_repr, Nat.repr_eq_ofList_toDigits, List.length_map,
      String.length_toList] at room
    omega
  have adv : advance names limits (.ok { s with
        cursor := .body 0 bytes.reverse, offset := s.offset + (framed bytes).length }) 44 =
      .ok { s with
        offset := s.offset + (encodeField bytes).length
        current := s.current.push (expectedCell s.offset bytes) } := by
    simp [advance, bind, Except.bind, hlast, Nat.not_le.mpr row,
      Nat.ne_of_lt col, Cursor.step, pure, Except.pure, framed, encodeField, expectedCell,
      Nat.repr_eq_ofList_toDigits, start]
    constructor
    · omega
    · congr 2; omega
  exact stepSection_not_at_start (.inl pos) adv

/-- Feeding remaining fields after cell 0 preserves offsets and accumulated cells. -/
private theorem stepSection_fields {names : Array String} {limits : Bounds}
    {sentinel : List UInt8} {s : Reader} (values : List (List UInt8)) (tail : List UInt8)
    (fits : ∀ bytes ∈ values, bytes.length ≤ limits.field ∧ bytes.length < 10 ^ 20)
    (room : s.offset + (values.flatMap encodeField).length ≤ limits.bytes)
    (row : s.rows.size < limits.rows) (width : s.current.size + values.length = names.size)
    (pos : 0 < s.current.size) (start : s.cursor = .header "") :
    stepSection names limits sentinel s (values.flatMap encodeField ++ tail) =
      stepSection names limits sentinel { s with
        offset := s.offset + (values.flatMap encodeField).length
        current := s.current ++ (expectedCells s.offset values).toArray } tail := by
  induction values generalizing s with
  | nil => simp [expectedCells]
  | cons x xs ih =>
    obtain ⟨fitsX, fitsRest⟩ := List.forall_mem_cons.mp fits
    simp only [List.flatMap_cons, List.length_append] at room
    simp only [List.length_cons] at width
    let next : Reader := { s with
      offset := s.offset + (encodeField x).length
      current := s.current.push (expectedCell s.offset x) }
    rw [List.flatMap_cons, List.append_assoc,
      stepSection_field x _ fitsX.1 fitsX.2 (by omega) row (by omega) pos start,
      ih (s := next) fitsRest (by dsimp [next]; omega) row (by simp [next]; omega)
        (by simp [next]) start]
    simp [next, expectedCells, Nat.add_assoc]

/-- Simplify {name}`advance` once the byte and row bounds are known to hold. -/
private theorem advance_within_bounds {names : Array String} {limits : Bounds}
    {s : Reader} {b : UInt8} (hroom : s.offset < limits.bytes) (hrow : s.rows.size < limits.rows) :
    advance names limits (.ok s) b =
      if s.current.size == names.size then
        if b == 10 && !names.isEmpty then
          .ok { offset := s.offset + 1, rows := s.rows.push s.current }
        else .error (problem names s "record LF")
      else
        match Cursor.step limits.field s.cursor b with
        | .failed => .error (problem names s "canonical length, exact payload and comma")
        | .done bytes =>
          .ok { cursor := .header "", offset := s.offset + 1,
                current := s.current.push ⟨s.offset - bytes.length, ⟨bytes.toArray⟩⟩,
                rows := s.rows }
        | c =>
          .ok { cursor := c, offset := s.offset + 1, current := s.current, rows := s.rows } := by
  simp [advance, bind, Except.bind, Nat.not_le.mpr hroom, Nat.not_le.mpr hrow,
    throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
  rfl

/-- Stepping one complete row starting at an exact row boundary leaves {lit}`sentinel`
untriggered even when a field payload equals {lit}`sentinel`, assuming {lit}`sentinel` starts
with a non-digit byte. -/
private theorem stepSection_row {names : Array String} {limits : Bounds}
    {sh : UInt8} {st : List UInt8} (hhead : sh < 48 ∨ 57 < sh)
    {offset : Nat} {rows : Array (Array Cell)} (values : List (List UInt8)) (tail : List UInt8)
    (fits : ∀ bytes ∈ values, bytes.length ≤ limits.field ∧ bytes.length < 10 ^ 20)
    (room : offset + (encodeRow values).length ≤ limits.bytes)
    (hrow : rows.size < limits.rows) (width : values.length = names.size)
    (nonempty : 0 < names.size) :
    stepSection names limits (sh :: st) { offset, rows } (encodeRow values ++ tail) =
      stepSection names limits (sh :: st)
        { offset := offset + (encodeRow values).length,
          rows := rows.push (expectedCells offset values).toArray } tail := by
  cases values with
  | nil =>
    simp at width
    omega
  | cons v0 vs =>
    obtain ⟨fits0, fitsRest⟩ := List.forall_mem_cons.mp fits
    have f0Room :
        offset + (encodeField v0).length + (vs.flatMap encodeField).length < limits.bytes := by
      simp only [encodeRow, List.flatMap_cons, List.length_append,
        List.length_cons, List.length_nil] at room
      omega
    have done0 := beforeComma v0 fits0.1 fits0.2
    obtain ⟨d, ds', hd, dlo, dhi⟩ := head_repr_digit v0.length
    have framedEq : framed v0 = d :: (ds' ++ [58] ++ v0) := by
      rw [framed, Nat.toString_eq_repr, hd]
      rfl
    have dne : sh ≠ d := by
      intro eq
      have := congrArg UInt8.toNat eq
      simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at hhead dlo dhi
      omega
    have hstrip : stripPrefix (sh :: st) (d :: ((ds' ++ [58] ++ v0) ++ [44] ++
        (vs.flatMap encodeField ++ [10] ++ tail))) = none := by
      simp [stripPrefix, dne]
    have hdne58 : d ≠ 58 := by
      intro eq
      have hnat : d.toNat = (58 : UInt8).toNat := congrArg UInt8.toNat eq
      have h58 : (58 : UInt8).toNat = 58 := rfl
      have h57 : (57 : UInt8).toNat = 57 := rfl
      simp only [UInt8.le_iff_toNat_le, h57] at dhi
      omega
    have hroom0 : offset < limits.bytes := by omega
    have adv0 : advance names limits (.ok { offset, rows }) d =
        .ok { cursor := Cursor.step limits.field (.header "") d,
              offset := offset + 1, current := #[], rows } := by
      simp [advance, bind, Except.bind, Nat.not_le.mpr hroom0,
        Nat.not_le.mpr hrow, Nat.ne_of_lt nonempty, Cursor.step, hdne58, dlo, dhi,
        pure, Except.pure]
    have h0step : stepSection names limits (sh :: st) { offset, rows }
        (d :: (ds' ++ [58] ++ v0 ++ [44] ++ vs.flatMap encodeField ++ [10] ++ tail)) =
        stepSection names limits (sh :: st)
          { cursor := Cursor.step limits.field (.header "") d,
            offset := offset + 1, current := #[], rows }
          (ds' ++ [58] ++ v0 ++ [44] ++ vs.flatMap encodeField ++ [10] ++ tail) := by
      have hempty : (!names.isEmpty && !(sh :: st).isEmpty &&
          (#[] : Array Cell).isEmpty && (Cursor.header "" == Cursor.header "")) = true := by
        simp [Array.isEmpty, Nat.ne_of_gt nonempty]
      rw [stepSection]
      simp only [hempty, ↓reduceIte]
      have hstrip0 : stripPrefix (sh :: st)
          (d :: (ds' ++ [58] ++ v0 ++ [44] ++ vs.flatMap encodeField ++ [10] ++ tail)) = none := by
        simp [stripPrefix, dne]
      rw [hstrip0]
      simp [adv0, bind, Except.bind]
    have doneTail : Cursor.feed limits.field (Cursor.step limits.field (.header "") d)
        (ds' ++ [58] ++ v0) = .body 0 v0.reverse := by
      change Cursor.feed limits.field (.header "") (d :: (ds' ++ [58] ++ v0)) = .body 0 v0.reverse
      rw [← framedEq]
      exact done0
    let next1 : Reader :=
      { cursor := Cursor.step limits.field (.header "") d,
        offset := offset + 1, current := #[], rows }
    have next1Away : 0 < next1.current.size ∨ next1.cursor ≠ .header "" :=
      .inr (Cursor.step_ne_empty_header limits.field (.header "") d)
    have tailLen : (ds' ++ [58] ++ v0).length + 1 = (framed v0).length := by
      have := congrArg List.length framedEq
      simp at this ⊢
      omega
    have rowEq : encodeRow (v0 :: vs) ++ tail =
        d :: (ds' ++ [58] ++ v0 ++ [44] ++ vs.flatMap encodeField ++ [10] ++ tail) := by
      rw [encodeRow, List.flatMap_cons]
      have henc : encodeField v0 = framed v0 ++ [44] := rfl
      rw [henc, framedEq]
      simp [List.cons_append, List.append_assoc]
    have preRoom : next1.offset + (ds' ++ [58] ++ v0).length ≤ limits.bytes := by
      dsimp [next1]
      have : (framed v0).length < (encodeField v0).length := by
        simp [encodeField, framed]
      omega
    rw [rowEq, h0step]
    have grpTail : ds' ++ [58] ++ v0 ++ [44] ++ vs.flatMap encodeField ++ [10] ++ tail =
        (ds' ++ [58] ++ v0) ++ ([44] ++ (vs.flatMap encodeField ++ ([10] ++ tail))) := by
      simp [List.append_assoc]
    rw [grpTail, stepSection_prefixBody next1Away preRoom hrow nonempty doneTail]
    let preComma : Reader := {
      cursor := .body 0 v0.reverse,
      offset := next1.offset + (ds' ++ [58] ++ v0).length,
      current := #[],
      rows
    }
    have hpreOff : preComma.offset = offset + (framed v0).length := by
      have hlen := congrArg List.length framedEq
      dsimp [preComma, next1]
      omega
    have hlast : preComma.offset < limits.bytes := by
      have : (encodeField v0).length = (framed v0).length + 1 := by
        simp [encodeField, framed]; omega
      omega
    have hoff : preComma.offset + 1 = offset + (encodeField v0).length := by
      have : (encodeField v0).length = (framed v0).length + 1 := by
        simp [encodeField, framed]; omega
      omega
    have advComma : advance names limits (.ok preComma) 44 = .ok {
        offset := offset + (encodeField v0).length,
        current := #[expectedCell offset v0],
        rows } := by
      have hneSz : (preComma.current.size == names.size) = false := by
        simp [preComma, Nat.ne_of_lt nonempty]
      have hstep44 : Cursor.step limits.field preComma.cursor 44 = .done v0 := by
        simp [preComma, Cursor.step]
      have hcell' : preComma.offset - v0.length = offset + (toString v0.length).length + 1 := by
        rw [hpreOff]
        simp [framed, Nat.repr_eq_ofList_toDigits]
        omega
      rw [advance_within_bounds hlast hrow]
      simp only [hneSz, Bool.false_eq_true, ↓reduceIte, hstep44]
      simp only [preComma, expectedCell, hoff, hcell']
      rfl
    rw [List.cons_append, List.nil_append,
      stepSection_not_at_start (.inr (by simp [preComma])) advComma]
    let mid : Reader := {
      offset := offset + (encodeField v0).length,
      current := #[expectedCell offset v0],
      rows
    }
    have midWidth : mid.current.size + vs.length = names.size := by
      simpa [mid, Nat.add_comm] using width
    rw [stepSection_fields (s := mid) vs ([10] ++ tail) fitsRest
      (by dsimp [mid]; omega) hrow midWidth (by simp [mid]) rfl]
    let endFields : Reader := {
      offset := offset + (encodeField v0).length + (vs.flatMap encodeField).length,
      current := #[expectedCell offset v0] ++
        (expectedCells (offset + (encodeField v0).length) vs).toArray,
      rows
    }
    have endCount : endFields.current.size = names.size := by
      simp [endFields, cellCount]
      simpa using width
    have advLF : advance names limits (.ok endFields) 10 = .ok {
        offset := offset + (encodeRow (v0 :: vs)).length,
        rows := rows.push (expectedCells offset (v0 :: vs)).toArray } := by
      have hlast2 : endFields.offset < limits.bytes := by dsimp [endFields]; omega
      have heqB : (endFields.current.size == names.size) = true := beq_iff_eq.mpr endCount
      have hne : ((10 : UInt8) == 10 && !names.isEmpty) = true := by
        simp [Array.isEmpty, Nat.ne_of_gt nonempty]
      rw [advance_within_bounds hlast2 hrow]
      simp only [heqB, hne, ↓reduceIte]
      simp [endFields, encodeRow, expectedCells, List.flatMap_cons, Nat.add_assoc]
    exact stepSection_not_at_start (.inl (by simp [mid])) advLF

/-- Expected array of rows decoded starting at {lit}`offset`. -/
@[expose] public def expectedRows (offset : Nat) : List (List (List UInt8)) → List (Array Cell)
  | [] => []
  | row :: rest =>
    (expectedCells offset row).toArray :: expectedRows (offset + (encodeRow row).length) rest

/-- Advance {name}`stepSection` across a complete table up to the trailing sentinel. -/
private theorem stepSection_rows {names : Array String} {limits : Bounds}
    {sh : UInt8} {st : List UInt8} (hhead : sh < 48 ∨ 57 < sh)
    {offset : Nat} {rows : Array (Array Cell)} (table : List (List (List UInt8)))
    (tail : List UInt8)
    (fits : ∀ row ∈ table, ∀ bytes ∈ row, bytes.length ≤ limits.field ∧ bytes.length < 10 ^ 20)
    (widths : ∀ row ∈ table, row.length = names.size)
    (room : offset + (table.flatMap encodeRow).length ≤ limits.bytes)
    (hrows : rows.size + table.length ≤ limits.rows)
    (nonempty : 0 < names.size) :
    stepSection names limits (sh :: st) { offset, rows }
        (table.flatMap encodeRow ++ (sh :: st) ++ tail) =
      .ok (rows ++ (expectedRows offset table).toArray, tail) := by
  induction table generalizing offset rows with
  | nil =>
    have hempty : (!names.isEmpty && !(sh :: st).isEmpty &&
        (#[] : Array Cell).isEmpty && (Cursor.header "" == Cursor.header "")) = true := by
      simp [Array.isEmpty, Nat.ne_of_gt nonempty]
    have hsp : stripPrefix (sh :: st) (sh :: (st ++ tail)) = some tail := by
      simpa [List.cons_append] using stripPrefix_append (sh :: st) tail
    change stepSection names limits (sh :: st) { offset, rows } (sh :: (st ++ tail)) = _
    rw [stepSection]
    simp only [hempty, ↓reduceIte, hsp, expectedRows]
    simp
  | cons row rest ih =>
    obtain ⟨fitsRow, fitsRest⟩ := List.forall_mem_cons.mp fits
    obtain ⟨widthRow, widthRest⟩ := List.forall_mem_cons.mp widths
    simp only [List.flatMap_cons, List.length_append] at room
    simp only [List.length_cons] at hrows
    rw [List.flatMap_cons, List.append_assoc, List.append_assoc]
    rw [stepSection_row hhead row _ fitsRow (by omega) (by omega) widthRow nonempty]
    rw [← List.append_assoc]
    rw [ih fitsRest widthRest (by omega) (by simp; omega)]
    simp [expectedRows]

/--
Decoding a nonce-terminated section of bounded {name}`encodeRow` records recovers the exact cells
and trailing suffix after the sentinel, for any non-digit-prefixed sentinel even when payloads
contain the sentinel bytes verbatim.
-/
public theorem decodeUntil_encodeRows {columns : Array String} {limits : Bounds}
    {sentinel suffix : List UInt8} (table : List (List (List UInt8)))
    (sentinelHead : match sentinel with | [] => False | b :: _ => b < 48 ∨ 57 < b)
    (fits : ∀ row ∈ table, ∀ bytes ∈ row, bytes.length ≤ limits.field ∧ bytes.length < 10 ^ 20)
    (widths : ∀ row ∈ table, row.length = columns.size)
    (room : (table.flatMap encodeRow).length ≤ limits.bytes)
    (rowBound : table.length ≤ limits.rows)
    (nonempty : 0 < columns.size) :
    decodeUntil columns ⟨sentinel.toArray⟩
        ⟨((table.flatMap encodeRow) ++ sentinel ++ suffix).toArray⟩ limits =
      .ok ((expectedRows 0 table).toArray, ⟨suffix.toArray⟩) := by
  cases sentinel with
  | nil => exact False.elim sentinelHead
  | cons sh st =>
    have hroom : 0 + (table.flatMap encodeRow).length ≤ limits.bytes := by simpa using room
    have hstep := stepSection_rows (names := columns) (limits := limits) (st := st)
      (offset := 0) (rows := #[])
      sentinelHead table suffix fits widths hroom (by simpa using rowBound) nonempty
    have hstep' : stepSection columns limits (sh :: st) {}
        (table.flatMap encodeRow ++ sh :: (st ++ suffix)) =
        .ok ((expectedRows 0 table).toArray, suffix) := by
      simpa [List.cons_append, List.append_assoc] using hstep
    simp [decodeUntil, bind, Except.bind, pure, Except.pure, hstep']

end Tmux.Protocol
