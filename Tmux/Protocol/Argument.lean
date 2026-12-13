module

public import Tmux.Error

/-! Inverse of the reviewed tmux {lit}`q/a` argument escapes. Operate on bytes until a
field declares that its result should be UTF-8. -/

namespace Tmux.Protocol

/-- Translate one named tmux argument escape. Octal sequences consume three digits separately. -/
private def unescape : UInt8 → Option UInt8
  | 97 => some 7
  | 98 => some 8
  | 116 => some 9
  | 110 => some 10
  | 118 => some 11
  | 102 => some 12
  | 114 => some 13
  | c => if "\\~'\"#;${}%".toUTF8.data.contains c then some c else none

/-- Decode exactly three octal digits representing a single byte. -/
public def octal? (a b c : UInt8) : Option UInt8 := do
  guard (48 ≤ a && a ≤ 51 && 48 ≤ b && b ≤ 55 && 48 ≤ c && c ≤ 55)
  return (a - 48) * 64 + (b - 48) * 8 + (c - 48)

/-- Decode one tmux argument expansion without the printer LF. No shell evaluation occurs.
This accepts the 3.7+ byte escapes used by the supported projection. -/
public def argument (word : ByteArray) : Except Error ByteArray := do
  let failure := fun i => Error.decode ⟨"q/a", i, "one complete escaped argument", 0⟩
  let some first := word[0]? | throw (failure 0)
  let quoted := first == 34 || first == 39
  if quoted && (word.size < 2 || word[word.size - 1]? != some first) then throw (failure 0)
  let start := if quoted then 1 else 0
  let stop := word.size - start
  let mut out := ByteArray.empty
  let mut skip := 0
  for i in [start:stop] do
    if skip > 0 then
      skip := skip - 1
      continue
    let some c := word[i]? | throw (failure i)
    if c < 32 || c == 127 || (quoted && c == first) then throw (failure i)
    if c != 92 then
      if !quoted && (c == 32 || c == 34 || c == 39) then throw (failure i)
      out := out.push c
      continue
    if i + 1 ≥ stop then throw (failure i)
    let some a := word[i + 1]? | throw (failure i)
    if let some raw := unescape a then
      out := out.push raw
      skip := 1
    else
      if i + 3 ≥ stop then throw (failure i)
      let some b := word[i + 2]? | throw (failure i)
      let some d := word[i + 3]? | throw (failure i)
      let some byte := octal? a b d | throw (failure i)
      out := out.push byte
      skip := 3
  return out

end Tmux.Protocol
