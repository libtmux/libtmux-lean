module

public import Tmux.Model
import Std.Data.String.ToNat
import Init.Data.String.Lemmas.TakeDrop

/-! A successful parse identifies the exact wire spelling. For an unsigned 32-bit ID
the converse also holds. Decimal lengths below the framing limit use the same parser. -/

namespace Tmux

/-- A base-ten digit fits in one UTF-8 byte. -/
private theorem digit_size {n : Nat} (h : n < 10) : n.digitChar.utf8Size = 1 := by
  rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
  change n.digitChar.toNat ≤ 127
  rw [Nat.toNat_digitChar_of_lt_ten h]
  omega

/-- Each digit of the canonical representation contributes exactly one byte. -/
public theorem decimal_bytes (n : Nat) : (toString n).utf8ByteSize = n.repr.length := by
  rw [Nat.toString_eq_repr]
  by_cases h : n < 10
  · rw [Nat.repr_of_lt h, String.utf8ByteSize_singleton, digit_size h]
    simp
  · have ih := decimal_bytes (n / 10)
    rw [Nat.toString_eq_repr] at ih
    rw [Nat.repr_of_ge (by omega), String.utf8ByteSize_append, ih,
      String.utf8ByteSize_singleton, digit_size (Nat.mod_lt n (by decide))]
    simp
termination_by n

/-- The unsigned wire representation decodes at any enclosing limit, up to twenty digits. -/
public theorem decimal?_toString {n limit : Nat} (bound : n ≤ limit) (length : n < 10 ^ 20) :
    decimal? (toString n) limit = some n := by
  have h : (toString n).utf8ByteSize ≤ 20 := by
    rw [decimal_bytes]
    exact (Nat.length_repr_le_iff (by decide)).mpr length
  rw [Nat.toString_eq_repr] at h
  simp [decimal?, guard, h, bound]

/-- A parsed ID always reproduces its input, including the kind-specific prefix. -/
public theorem Id.render_of_parse? {k : Kind} {s : String} {id : Id k}
    (h : Id.parse? k s = some id) : id.render = s := by
  unfold Id.parse? at h
  cases hx : decimal? (s.drop 1).copy with
  | none => simp [hx] at h
  | some n =>
    simp [hx] at h
    rw [← h.2, h.1]

/-- Parsing a rendered 32-bit ID returns the same nominal value. -/
public theorem Id.parse?_render {k : Kind} (id : Id k) (h : id.value ≤ 4294967295) :
    Id.parse? k id.render = some id := by
  have digits : (id.render.drop 1).copy = id.value.repr := by
    apply String.toList_inj.mp
    simp [String.toList_copy_drop, Id.render]
  have h' := decimal?_toString h (by omega)
  rw [Nat.toString_eq_repr] at h'
  simp [Id.parse?, digits, h']

/-- One native wire identity cannot be read as two different kinds. -/
public theorem Id.kind_of_parse? {k j : Kind} {s : String} {a : Id k} {b : Id j}
    (ha : Id.parse? k s = some a) (hb : Id.parse? j s = some b) : k = j := by
  have h := congrArg String.toList ((render_of_parse? ha).trans (render_of_parse? hb).symm)
  simp [Id.render] at h
  cases k <;> cases j <;> simp_all [Kind.sigil]

end Tmux
