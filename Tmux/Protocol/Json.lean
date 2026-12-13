module

public import Tmux.Error

/-! The bounded JSON subset used by query and layout records. Objects retain their
members until key uniqueness has been checked. Only integral numbers are accepted. -/

namespace Tmux.Internal.Json

/-- The parts of JSON accepted by tmux layout and query schemas. -/
public inductive Value where
  /-- Signed, canonical decimal. -/
  | number (n : Int)
  /-- Unicode string. -/
  | text (s : String)
  /-- Boolean literal. -/
  | flag (b : Bool)
  /-- Ordered elements. -/
  | array (items : Array Value)
  /-- Ordered, distinct keys and values. -/
  | object (entries : Array (String × Value))

/-- Allocation and recursion bounds applied before schema interpretation. -/
public structure Limits where
  /-- Total encoded bytes. -/
  bytes : Nat := 65536
  /-- Maximum container or scalar nesting. -/
  depth : Nat := 40
  /-- Total containers and scalars. -/
  nodes : Nat := 2048
  /-- Maximum number of entries per object or array. -/
  entries : Nat := 256
  /-- Maximum UTF-8 bytes in one decoded string. -/
  text : Nat := 4096

private def nibble (n : Nat) : Char := Char.ofNat (if n < 10 then n + 48 else n + 87)

/-- Quote a Unicode string, escaping every ASCII control character. -/
public def quote (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '"' || c == '\\' then
      out := (out.push '\\').push c
    else if c.toNat < 32 then
      out := ((out ++ "\\u00").push (nibble (c.toNat / 16))).push (nibble (c.toNat % 16))
    else out := out.push c
  return out.push '"'

private structure Input where
  chars : Array Char
  limits : Limits
  pos : Nat := 0
  nodes : Nat := 0

private abbrev Read := StateT Input (Except Error)

private def bad (path reason : String) : Read α := do
  throw (.invalid s!"{path} at character {(← get).pos}: {reason}")

private def peek : Read (Option Char) := do
  let s ← get
  return s.chars[s.pos]?

private def advance : Read Unit := modify fun s => { s with pos := s.pos + 1 }

private def takeChar (path : String) : Read Char := do
  let some c ← peek | bad path "unexpected end"
  advance
  return c

private def eat (c : Char) : Read Bool := do
  if (← peek) != some c then return false
  advance
  return true

private def expect (path : String) (c : Char) : Read Unit := do
  unless ← eat c do bad path s!"expected '{c}'"

private def spaces : Read Unit := do
  for _ in [:(← get).chars.size] do
    let some c ← peek | break
    if ![' ', '\n', '\r', '\t'].contains c then break
    advance

private def hex4 (path : String) : Read Nat := do
  let mut v := 0
  for _ in [:4] do
    let c := (← takeChar path).toLower
    if c.isDigit then v := v * 16 + (c.toNat - 48)
    else if 'a' ≤ c && c ≤ 'f' then v := v * 16 + (c.toNat - 87)
    else bad path "invalid Unicode escape"
  return v

private def escaped (path : String) : Read Char := do
  match ← takeChar path with
  | '"' => return '"'
  | '\\' => return '\\'
  | '/' => return '/'
  | 'b' => return '\x08'
  | 'f' => return '\x0c'
  | 'n' => return '\n'
  | 'r' => return '\r'
  | 't' => return '\t'
  | 'u' =>
    let n ← hex4 path
    if n < 0xd800 || n > 0xdfff then return Char.ofNat n
    if n ≥ 0xdc00 then bad path "isolated low surrogate"
    expect path '\\'
    expect path 'u'
    let lo ← hex4 path
    unless 0xdc00 ≤ lo && lo < 0xe000 do bad path "expected low surrogate"
    return Char.ofNat (0x10000 + (n - 0xd800) * 1024 + (lo - 0xdc00))
  | _ => bad path "unknown string escape"

private def string (path : String) : Read String := do
  expect path '"'
  let bound := (← get).limits.text
  let mut out := ""
  for _ in [:bound + 1] do
    let c ← takeChar path
    if c == '"' then return out
    if c.toNat < 32 then bad path "unescaped control"
    let decoded ← if c == '\\' then escaped path else pure c
    out := out.push decoded
    if out.utf8ByteSize > bound then break
  bad path "string too long"

private def integer (path : String) : Read Value := do
  let neg ← eat '-'
  let mut digits := ""
  for _ in [:21] do
    let some c ← peek | break
    if !c.isDigit then break
    digits := digits.push c
    advance
  let some n := digits.toNat? | bad path "expected integer"
  if digits.utf8ByteSize > 20 || toString n != digits || (neg && n == 0) then
    bad path "noncanonical or excessive integer"
  return .number (if neg then -(Int.ofNat n) else Int.ofNat n)

private def readValue (path : String) : Nat → Read Value
  | 0 => bad path "excessive nesting"
  | depth + 1 => do
    spaces
    let state ← get
    if state.nodes ≥ state.limits.nodes then bad path "too many values"
    modify fun s => { s with nodes := s.nodes + 1 }
    let some c ← peek | bad path "missing value"
    match c with
    | '"' => return .text (← string path)
    | 't' | 'f' =>
      let value := c == 't'
      for letter in (toString value).toList do expect path letter
      return .flag value
    | '[' =>
      advance
      spaces
      if ← eat ']' then return .array #[]
      let mut elements := #[]
      for i in [:state.limits.entries] do
        elements := elements.push (← readValue s!"{path}[{i}]" depth)
        spaces
        if ← eat ']' then return .array elements
        expect path ','
      bad path "too many array elements"
    | '{' =>
      advance
      spaces
      if ← eat '}' then return .object #[]
      let mut fields : Array (String × Value) := #[]
      for _ in [:state.limits.entries] do
        spaces
        let key ← string path
        if fields.any (·.1 == key) then bad path "duplicate key"
        spaces
        expect path ':'
        fields := fields.push (key, ← readValue (path ++ "." ++ key) depth)
        spaces
        if ← eat '}' then return .object fields
        expect path ','
      bad path "too many object fields"
    | _ => integer path

/-- Parse one complete bounded document, checking even escaped keys for duplicates. -/
public def parse (source : String) (limits : Limits := {}) : Except Error Value := do
  if source.utf8ByteSize > limits.bytes then throw (.invalid "$: byte limit")
  let parser : Read Value := do
    let v ← readValue "$" limits.depth
    spaces
    if (← peek).isSome then bad "$" "trailing input"
    return v
  return (← parser.run ⟨source.toList.toArray, limits, 0, 0⟩).1

end Tmux.Internal.Json
