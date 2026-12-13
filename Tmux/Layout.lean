module

public import Tmux.Model
import Tmux.Protocol.Json

/-! Decode a complete native layout before treating it as geometry. Coordinates are
zero-based in cells. A single separator belongs to neither neighboring tile. -/

public section
namespace Tmux

/-- Syntax of the captured layout. Control clients negotiate this independently. -/
inductive LayoutEncoding where
  /-- A four-digit hexadecimal checksum followed by a cell tree. -/
  | legacy
  /-- tmux's version 2 JSON subset. -/
  | json
deriving Repr, BEq, DecidableEq

/-- Native cell rectangle. Floating panes may start outside the tiled window. -/
structure Geometry where
  /-- Columns. -/
  width : Nat
  /-- Rows. -/
  height : Nat
  /-- Left column. -/
  left : Int
  /-- Top row. -/
  top : Int
deriving Repr, BEq, DecidableEq

/-- Dimensions and coordinates accepted by the bounded layout reader. -/
@[expose] def Geometry.valid (g : Geometry) : Bool :=
  g.width > 0 && g.width ≤ 10000 && g.height > 0 && g.height ≤ 10000 &&
    g.left.natAbs ≤ 10000 && g.top.natAbs ≤ 10000

/-- Focus and pane index fields are available only in version 2. -/
inductive LayoutMetadata where
  /-- The wire version has no pane index or focus record. -/
  | legacy
  /-- Window-relative index, current focus and optional position in the recent pane list. -/
  | json (index : Nat) (active : Bool) (last : Option Nat)
deriving Repr, BEq

/-- One physical pane in a layout. -/
structure LayoutPane where
  /-- The ID supplied by the server. -/
  id : PaneId
  /-- Size and position in the captured layout. -/
  geometry : Geometry
  /-- Index and focus evidence according to the encoding. -/
  metadata : LayoutMetadata
deriving Repr, BEq

/-- A rectangular partition after removing floating leaves. -/
inductive Tile where
  /-- A tiled pane. -/
  | pane (value : LayoutPane)
  /-- Children in separator order, across for horizontal, down for vertical. -/
  | split (geometry : Geometry) (horizontal : Bool) (children : Array Tile)
deriving Repr

/-- Bounding rectangle of a tile and its separators. -/
@[expose] def Tile.bounds : Tile → Geometry
  | .pane p => p.geometry
  | .split g .. => g

/-- A pane outside the tiled partition. -/
structure FloatingPane where
  /-- The floating leaf. -/
  pane : LayoutPane
  /-- Zero is the top of the floating stack. -/
  z : Nat
deriving Repr, BEq

/-- A pane's place in this layout. Modal status is a separate observation. -/
inductive PanePlacement where
  /-- A member of the rectangular partition. -/
  | tiled (geometry : Geometry)
  /-- An independent rectangle at a stacking position. -/
  | floating (geometry : Geometry) (z : Nat)
deriving Repr, BEq

/-- One validated layout. `source` is the exact captured text for a later restore. -/
structure Layout where
  private mk ::
  /-- The actual wire version. -/
  encoding : LayoutEncoding
  /-- No tiled root remains when every pane floats. -/
  tiles : Option Tile
  /-- All floating panes, top first. -/
  floating : Array FloatingPane
  /-- Physical leaves, once each, in native tree order. -/
  panes : Array LayoutPane
  /-- Unmodified layout text. -/
  source : String
deriving Repr

namespace Layout

/-- Look up a pane by ID within the coverage of this wire version. -/
def placement? (l : Layout) (id : PaneId) : Option PanePlacement := do
  if let some f := l.floating.find? (·.pane.id == id) then
    return .floating f.pane.geometry f.z
  let p ← l.panes.find? (·.id == id)
  return .tiled p.geometry

/-- Rotate right once and add each payload byte, with 16-bit wraparound. -/
def checksum (payload : String) : UInt16 :=
  payload.toUTF8.data.foldl (fun acc byte =>
    ((acc >>> 1) ||| (acc <<< 15)) + byte.toUInt16) 0

private def invalid (message : String) := Error.invalid ("layout: " ++ message)

private inductive Cell where
  | leaf (p : LayoutPane) (z : Option Nat)
  | branch (g : Geometry) (horizontal : Bool) (children : Array Cell)

private structure Input where
  data : Array Char
  pos : Nat := 0

private abbrev Read := StateT Input (Except Error)

private def peek : Read (Option Char) := do
  let input ← get
  return input.data[input.pos]?

private def advance : Read Unit := modify fun i => { i with pos := i.pos + 1 }

private def take (c : Char) : Read Unit := do
  unless (← peek) == some c do throw (invalid s!"expected {c} at {(← get).pos}")
  advance

private def number : Read Nat := do
  let mut word := ""
  for _ in [:10] do
    let some c ← peek | break
    unless c.isDigit do break
    word := word.push c
    advance
  let some n := decimal? word | throw (invalid s!"expected decimal at {(← get).pos}")
  return n

private def offset : Read Int := do
  if (← peek) == some '-' then
    advance
    let n ← number
    if n == 0 then throw (invalid "negative zero")
    return -Int.ofNat n
  return Int.ofNat (← number)

private def rectangle : Read Geometry := do
  let w ← number
  take 'x'
  let h ← number
  take ','
  let x ← offset
  take ','
  return ⟨w, h, x, ← offset⟩

private def legacyCell : Nat → Read Cell
  | 0 => throw (invalid "nesting limit")
  | depth + 1 => do
    let g ← rectangle
    let next ← peek
    if next == some ',' then
      advance
      return .leaf ⟨⟨← number⟩, g, .legacy⟩ none
    let across := next == some '{'
    take (if across then '{' else '[')
    let mut children := #[]
    for i in [:256] do
      children := children.push (← legacyCell depth)
      if (← peek) != some ',' then break
      if i == 255 then throw (invalid "split arity limit")
      advance
    take (if across then '}' else ']')
    return .branch g across children

private def legacy : Read (Cell × Array LayoutPane) := do
  let root ← legacyCell 32
  let mut floats := #[]
  if (← peek) == some '<' then
    advance
    for i in [:256] do
      let .leaf p _ ← legacyCell 1 | throw (invalid "expected a floating leaf")
      floats := floats.push p
      if (← peek) != some ',' then break
      if i == 255 then throw (invalid "floating pane limit")
      advance
    take '>'
  if (← peek).isSome then throw (invalid "trailing input")
  return (root, floats)

private def parseLegacy (s : String) : Except Error (Cell × Array LayoutPane) := do
  let header := (s.take 4).toString
  unless header.length == 4 && (s.drop 4).startsWith "," do
    throw (invalid "missing checksum")
  let mut expected := 0
  for c in header.toList do
    let value := if c.isDigit then c.toNat - '0'.toNat
      else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 'a'.toNat + 10
      else 16
    if value > 15 then throw (invalid "expected a hexadecimal checksum")
    expected := 16 * expected + value
  let payload := (s.drop 5).toString
  unless (checksum payload).toNat == expected do throw (invalid "checksum mismatch")
  return (← legacy.run { data := payload.toList.toArray }).1

open Internal.Json
private abbrev Fields := Array (String × Value)

private def lookup (fields : Fields) (name : String) : Option Value :=
  (fields.find? (·.1 == name)).map Prod.snd

private def keys (fields : Fields) (allowed : List String) : Except Error Unit := do
  for (key, _) in fields do
    unless allowed.contains key do throw (invalid s!"unknown member {key}")

private def nat (n : Int) : Except Error Nat := do
  if n < 0 || n > 2147483647 then throw (invalid "out of range index")
  return n.toNat

private def intField (fields : Fields) (name : String) : Except Error Int := do
  let some (.number n) := lookup fields name | throw (invalid s!"expected numeric {name}")
  return n

private def optionalIndex (fields : Fields) (name : String) : Except Error (Option Nat) := do
  match lookup fields name with
  | none => return none
  | some (.number n) => return some (← nat n)
  | _ => throw (invalid s!"bad index {name}")

private def jsonCell (v : Value) : Nat → Except Error Cell
  | 0 => throw (invalid "nesting limit")
  | depth + 1 => do
    let .object obj := v | throw (invalid "expected a cell object")
    let some (.text kind) := lookup obj "t" | throw (invalid "missing cell type")
    let g : Geometry := ⟨← nat (← intField obj "w"), ← nat (← intField obj "h"),
      ← intField obj "x", ← intField obj "y"⟩
    match kind with
    | "p" =>
      keys obj ["t", "w", "h", "x", "y", "I", "i", "a", "l", "z"]
      let some (.text target) := lookup obj "I" | throw (invalid "missing pane identity")
      let some id := Id.parse? .pane target | throw (invalid "bad pane identity")
      let index ← nat (← intField obj "i")
      let last ← optionalIndex obj "l"
      let active ← match lookup obj "a" with
        | none => pure false
        | some (.flag a) =>
          if last.isSome then throw (invalid "both active and recent")
          else pure a
        | _ => throw (invalid "expected boolean active flag")
      return .leaf ⟨id, g, .json index active last⟩ (← optionalIndex obj "z")
    | "h" | "v" =>
      keys obj ["t", "w", "h", "x", "y", "c"]
      let some (.array children) := lookup obj "c" | throw (invalid "missing children")
      return .branch g (kind == "h") (← children.mapM (fun child => jsonCell child depth))
    | _ => throw (invalid "unknown cell type")

private def parseJson (s : String) : Except Error Cell := do
  let .object obj ← Internal.Json.parse s { depth := 68, nodes := 8192 }
    | throw (invalid "expected an object")
  keys obj ["V", "L"]
  unless (← intField obj "V") == 2 do throw (invalid "unknown wire version")
  let some root := lookup obj "L" | throw (invalid "missing root")
  jsonCell root 32

/-- Check child offsets and extents along the split axis, including one separator
cell between consecutive tiles. No floating geometry participates. -/
@[expose] def covers (g : Geometry) (across : Bool) (rects : Array Geometry) : Bool := Id.run do
  let mut x := g.left
  let mut y := g.top
  for child in rects do
    unless child.left == x && child.top == y do return false
    if across then
      unless child.height == g.height do return false
      x := x + child.width + 1
    else
      unless child.width == g.width do return false
      y := y + child.height + 1
  if rects.isEmpty then return false
  if across then return x == g.left + g.width + 1
  return y == g.top + g.height + 1

private structure Seen where
  panes : Array LayoutPane := #[]
  floating : Array FloatingPane := #[]
  indexes : Array Nat := #[]
  recent : Array Nat := #[]
  active : Bool := false

private abbrev Check := StateT Seen (Except Error)

private def visit (p : LayoutPane) (z : Option Nat) : Check (Option Tile) := do
  let state ← get
  if state.panes.size ≥ 256 then throw (invalid "pane limit")
  unless p.geometry.valid do throw (invalid "out of range leaf")
  if state.panes.any (·.id == p.id) then throw (invalid s!"duplicate {p.id}")
  modify fun s => { s with panes := s.panes.push p }
  if let .json index active last := p.metadata then
    if active && state.active then throw (invalid "multiple active panes")
    if state.indexes.contains index then throw (invalid "duplicate pane index")
    modify fun s => { s with indexes := s.indexes.push index, active := s.active || active }
    if let some n := last then
      if state.recent.contains n then throw (invalid "duplicate recent index")
      modify fun s => { s with recent := s.recent.push n }
  if let some layer := z then
    if state.floating.any (·.z == layer) then throw (invalid "duplicate z position")
    modify fun s => { s with floating := s.floating.push ⟨p, layer⟩ }
    return none
  return some (.pane p)

private def partition (stack : Array LayoutPane) (cell : Cell) : Nat → Check (Option Tile)
  | 0 => throw (invalid "nesting limit")
  | depth + 1 => do
    match cell with
    | .leaf p z => visit p (z.orElse fun _ => stack.findIdx? (· == p))
    | .branch g across cells =>
      unless g.valid && cells.size ≥ 2 do throw (invalid "bad split size or arity")
      let mut children := #[]
      for child in cells do
        if let some tile ← partition stack child depth then children := children.push tile
      if children.isEmpty then return none
      unless covers g across (children.map Tile.bounds) do throw (invalid "gap or overlap")
      if let #[only] := children then return some only
      return some (.split g across children)

private def contiguous (indexes : Array Nat) (base : Nat) : Bool :=
  indexes.all fun n => n ≥ base && n < base + indexes.size

private def assemble (s : String) : Except Error Layout := do
  if s.utf8ByteSize > 65536 then throw (invalid "byte limit")
  let isJson := s.startsWith "{"
  let (tree, stack) ← if isJson then pure (← parseJson s, #[]) else parseLegacy s
  let (tiles, state) ← (partition stack tree 32).run {}
  if !isJson && state.floating.size != stack.size then
    throw (invalid "unmatched floating suffix")
  if let some t := tiles then
    if t.bounds.left != 0 || t.bounds.top != 0 then throw (invalid "nonzero tiled origin")
  if let some base := state.indexes.min? then
    unless contiguous state.indexes base do throw (invalid "noncontiguous pane indexes")
  unless contiguous state.recent 0 && contiguous (state.floating.map (·.z)) 0 do
    throw (invalid "noncontiguous focus or stacking order")
  return ⟨if isJson then .json else .legacy, tiles,
    state.floating.qsort (·.z < ·.z), state.panes, s⟩

/-- A successful decode exposes a nonempty set of distinct, bounded pane rectangles.
Further bounds and partition checks are performed during assembly. -/
@[expose] def WellFormed (layout : Layout) : Prop :=
  layout.panes.size > 0 ∧ (layout.panes.toList.map (·.id)).Nodup ∧
    ∀ p ∈ layout.panes.toList, p.geometry.valid = true

instance (layout : Layout) : Decidable layout.WellFormed := by
  unfold WellFormed
  infer_instance

/-- Decode one complete native layout with at most 256 panes and 32 cell levels.
The legacy checksum covers the full payload, including any floating suffix. -/
def parse (source : String) : Except Error Layout := do
  let layout ← assemble source
  if layout.WellFormed then return layout
  throw (invalid "invalid pane inventory")

end Layout
end Tmux
