module

public import Tmux.Command
public import Tmux.Control.Protocol
import all Tmux.Control.Protocol
import all Tmux.Protocol.Argument
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.String.Lemmas.TakeDrop

/-! The subprocess model interprets a trailing command separator. The control model
consumes exactly the quoted octal grammar emitted by the control writer. Native tmux
conformance remains a separate test for both models. -/

namespace Tmux.Command

/--
Model one argv word in a single command. An unprotected trailing semicolon would end
the command, so it has no single-word interpretation. Other punctuation stays literal.
-/
@[expose] public def singleWord? (s : String) : Option String :=
  if s.endsWith ";" then
    if s.endsWith "\\;" then some ((s.dropEnd 2).toString ++ ";") else none
  else some s

/-- Interpret an exact suffix in terms of Lean characters. -/
private theorem suffix (s pat : String) :
    s.endsWith pat = true ↔ ∃ xs, s.toList = xs ++ pat.toList := by
  rw [← String.endsWith_toSlice, String.Slice.endsWith_string_iff]
  simp [List.IsSuffix, eq_comm]

/-- A literal final separator survives even if another backslash precedes it. -/
public theorem singleWord?_escape (s : String) : singleWord? (escape s) = some s := by
  by_cases h : s.endsWith ";"
  · obtain ⟨xs, before⟩ := (suffix _ _).mp h
    have escaped : (escape s).toList = xs ++ ['\\', ';'] := by
      simp [escape, h, String.toList_copy_dropEnd, before]
    have semi : (escape s).endsWith ";" :=
      (suffix _ _).mpr ⟨xs ++ ['\\'], by simp [escaped]⟩
    have protectedEnd : (escape s).endsWith "\\;" :=
      (suffix _ _).mpr ⟨xs, by simp [escaped]⟩
    simp only [singleWord?, semi, protectedEnd, ↓reduceIte, Option.some.injEq]
    apply String.toList_inj.mp
    simp [String.toList_copy_dropEnd, escaped, before]
  · simp [singleWord?, escape, h]

/-- Every accepted vector preserves the number, boundaries, order and contents of its words. -/
public theorem argv_roundTrip {words wire : Array String} (h : argv words = .ok wire) :
    wire.map singleWord? = words.map some := by
  unfold argv at h
  split at h <;> try contradiction
  cases h
  simp [Array.map_map, Function.comp_def, singleWord?_escape]

end Tmux.Command

namespace Tmux.Control

/-- Each octal digit emitted by the writer is within the shared decoder's accepted range. -/
public theorem octal_escapeByte (b : UInt8) :
    Protocol.octal? (48 + b / 64) (48 + (b / 8) % 8) (48 + b % 8) = some b := by
  have limit := b.toNat_lt
  simp only [Protocol.octal?, guard, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    UInt8.toNat_add, UInt8.toNat_div, UInt8.toNat_mod, UInt8.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod]
  split
  · change some _ = some b
    rw [Option.some.injEq, ← UInt8.toNat_inj]
    simp only [UInt8.toNat_add, UInt8.toNat_div, UInt8.toNat_mod, UInt8.toNat_mul,
      UInt8.toNat_sub, UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceSub]
    omega
  · omega

/--
Read the contents of a control word up to its closing double quote. Return any suffix
separately so a proof can rule out consuming part of the following word.
-/
private def quoted : List UInt8 → Option (List UInt8 × List UInt8)
  | 34 :: tail => some ([], tail)
  | 92 :: x :: y :: z :: tail => do
    let b ← Protocol.octal? x y z
    let (rest, more) ← quoted tail
    return (b :: rest, more)
  | _ => none

/-- Interpret one quoted control word emitted by the reviewed writer grammar. -/
public def readWord? : List UInt8 → Option (List UInt8 × List UInt8)
  | 34 :: rest => quoted rest
  | _ => none

/-- The closing quote cannot be consumed by an octal payload, even for empty words. -/
private theorem quoted_roundTrip (bytes tail : List UInt8) :
    quoted (bytes.flatMap escapeByte ++ 34 :: tail) = some (bytes, tail) := by
  induction bytes with
  | nil => simp [quoted]
  | cons b rest ih =>
    rw [List.flatMap_cons, List.append_assoc]
    simp [escapeByte, quoted, octal_escapeByte, ih]

/-- Decoding the first word recovers all bytes and leaves the rest of the line untouched. -/
public theorem readWord?_encodeWord (bytes tail : List UInt8) :
    readWord? (encodeWord bytes ++ tail) = some (bytes, tail) := by
  simp [encodeWord, readWord?, quoted_roundTrip]

/-- Decode an exact number of words, requiring one space between them and a final LF. -/
public def readLine? : Nat → List UInt8 → Option (List (List UInt8))
  | 0, _ => none
  | 1, input => do
    let (word, rest) ← readWord? input
    guard (rest == [10])
    return [word]
  | n + 2, input => do
    let (word, 32 :: rest) ← readWord? input | none
    return word :: (← readLine? (n + 1) rest)

/-- A space separates complete encoded words. Even a final empty argument is recoverable. -/
private theorem words_roundTrip (bytes : List (List UInt8)) (nonempty : bytes ≠ []) :
    readLine? bytes.length (List.intercalate [32] (bytes.map encodeWord) ++ [10]) = some bytes := by
  induction bytes with
  | nil => contradiction
  | cons b tail ih =>
    cases tail with
    | nil =>
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        List.intercalate_singleton, readLine?, readWord?_encodeWord]
      rfl
    | cons c rest =>
      have h := ih (by simp)
      simp only [List.length_cons, List.map_cons, List.intercalate_cons_cons,
        List.append_assoc, List.cons_append, List.nil_append, readLine?, readWord?_encodeWord]
      simp only [List.length_cons, List.map_cons] at h
      simp [h]

/-- Every accepted control line preserves the complete vector of UTF-8 words in order. -/
public theorem encodeLine_roundTrip {args : Array String} {line : ByteArray}
    (ok : encodeLine args = .ok line) :
    readLine? args.size line.data.toList = some (args.toList.map (·.toUTF8.data.toList)) := by
  unfold encodeLine at ok
  split at ok <;> try contradiction
  rename_i allowed
  dsimp only at ok
  split at ok <;> try contradiction
  change Except.ok _ = Except.ok line at ok
  cases ok
  have nonempty : args.toList.map (·.toUTF8.data.toList) ≠ [] := by
    simp_all
  simpa [Function.comp_def] using words_roundTrip _ nonempty

end Tmux.Control
