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

/-- One validated layout. {lit}`source` is the exact captured text for a later restore. -/
structure Layout where
  /-- Preserves the validated relationship between the tree, stacking order and wire text. -/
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

/-- Identify layout failures separately from FORMAT framing errors. -/
private def invalid (message : String) := Error.invalid ("layout: " ++ message)

/--
Keep native children together until validation separates floating leaves from the tiled tree.
-/
private inductive Cell where
  /--
  Carry a version 2 stacking index when present. Legacy stacking arrives in a separate suffix.
  -/
  | leaf (p : LayoutPane) (z : Option Nat)
  /-- Preserve the original bounds while validating the child partition. -/
  | branch (g : Geometry) (horizontal : Bool) (children : Array Cell)

/-- Bounded input cursor for a legacy layout's checksummed payload. -/
private structure Input where
  /-- Characters after the four-digit checksum and comma. -/
  data : Array Char
  /-- Zero-based character offset in the payload. -/
  pos : Nat := 0

/-- Propagate the first invalid token without returning a partial layout. -/
private abbrev Read := StateT Input (Except Error)

/-- Inspect the delimiter without consuming the next cell. -/
private def peek : Read (Option Char) := do
  let input ← get
  return input.data[input.pos]?

/-- Move past one validated character. -/
private def advance : Read Unit := modify fun i => { i with pos := i.pos + 1 }

/-- Consume one required delimiter or report its expected position. -/
private def take (c : Char) : Read Unit := do
  unless (← peek) == some c do throw (invalid s!"expected {c} at {(← get).pos}")
  advance

/-- Read a canonical unsigned 32-bit component, rejecting empty input and padding. -/
private def number : Read Nat := do
  let mut word := ""
  for _ in [:10] do
    let some c ← peek | break
    unless c.isDigit do break
    word := word.push c
    advance
  let some n := decimal? word | throw (invalid s!"expected decimal at {(← get).pos}")
  return n

/-- Permit negative positions for floating panes while rejecting negative zero. -/
private def offset : Read Int := do
  if (← peek) == some '-' then
    advance
    let n ← number
    if n == 0 then throw (invalid "negative zero")
    return -Int.ofNat n
  return Int.ofNat (← number)

/-- Read the dimensions and offsets shared by legacy leaves and internal splits. -/
private def rectangle : Read Geometry := do
  let w ← number
  take 'x'
  let h ← number
  take ','
  let x ← offset
  take ','
  return ⟨w, h, x, ← offset⟩

/-- Descend through brace or bracket groups under the depth and child-count limits. -/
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

/-- Read the root, any 3.7 stacking suffix and the exact end of the payload. -/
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

/-- Verify all four hexadecimal digits against the payload before parsing its geometry. -/
private def parseLegacy (s : String) : Except Error (Cell × Array LayoutPane) := do
  let header := (s.take 4).toString
  unless header.length == 4 && (s.drop 4).startsWith "," do
    throw (invalid "missing checksum")
  let expected ← header.toUTF8.data.foldlM (fun acc byte => do
    let c := Char.ofNat byte.toNat
    let value := if c.isDigit then c.toNat - '0'.toNat
      else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 'a'.toNat + 10
      else 16
    if value > 15 then throw (invalid "expected a hexadecimal checksum")
    return 16 * acc + value) 0
  let payload := (s.drop 5).toString
  unless (checksum payload).toNat == expected do throw (invalid "checksum mismatch")
  return (← legacy.run { data := payload.foldl (·.push ·) #[] }).1

open Internal.Json
/-- Retain the JSON members after the shared reader has rejected duplicate keys. -/
private abbrev Fields := Array (String × Value)

/-- Distinguish an omitted member from one present with the wrong type. -/
private def lookup (fields : Fields) (name : String) : Option Value :=
  (fields.find? (·.1 == name)).map Prod.snd

/-- Reject extra JSON keys so an unknown layout extension cannot silently lose semantics. -/
private def keys (fields : Fields) (allowed : List String) : Except Error Unit := do
  for (key, _) in fields do
    unless allowed.contains key do throw (invalid s!"unknown member {key}")

/-- Check the nonnegative signed integer range used for pane indices. -/
private def nat (n : Int) : Except Error Nat := do
  if n < 0 || n > 2147483647 then throw (invalid "out of range index")
  return n.toNat

/-- Require an integer even when the expected value might be zero. -/
private def intField (fields : Fields) (name : String) : Except Error Int := do
  let some (.number n) := lookup fields name | throw (invalid s!"expected numeric {name}")
  return n

/-- Preserve absence while checking the type and range of any supplied index. -/
private def optionalIndex (fields : Fields) (name : String) : Except Error (Option Nat) := do
  match lookup fields name with
  | none => return none
  | some (.number n) => return some (← nat n)
  | _ => throw (invalid s!"bad index {name}")

/-- Interpret version 2 leaves and splits without accepting fields from the other cell shape. -/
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

/--
Require an explicit version 2 envelope and limit cell recursion independently of JSON nesting.
-/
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

/-- Track identity, stacking and focus across the whole tree while checking each split locally. -/
private structure Seen where
  /-- Leaves in traversal order, including each floating ID exactly once. -/
  panes : Array LayoutPane := #[]
  /-- Floating leaves before ordering by their z positions. -/
  floating : Array FloatingPane := #[]
  /-- Assigned version 2 pane indices for uniqueness and continuity checks. -/
  indexes : Array Nat := #[]
  /-- Positions in the most recently focused pane list. -/
  recent : Array Nat := #[]
  /-- Whether a preceding leaf has already claimed focus. -/
  active : Bool := false

/-- Accumulate global layout invariants while traversing native cells. -/
private abbrev Check := StateT Seen (Except Error)

/-- Validate and record pane focus/index metadata without altering {name}`Seen.panes`. -/
private def recordMeta (state : Seen) (p : LayoutPane) : Except Error Seen :=
  let next0 := { state with panes := state.panes.push p }
  match p.metadata with
  | .legacy => .ok next0
  | .json index active last =>
    if active && state.active then .error (invalid "multiple active panes")
    else if state.indexes.contains index then .error (invalid "duplicate pane index")
    else
      let next1 := { next0 with
        indexes := next0.indexes.push index, active := next0.active || active }
      match last with
      | none => .ok next1
      | some n =>
        if state.recent.contains n then .error (invalid "duplicate recent index")
        else .ok { next1 with recent := next1.recent.push n }

/-- Record one identity and return a tile only for a nonfloating leaf. -/
private def visit (p : LayoutPane) (z : Option Nat) : Check (Option Tile) := fun state =>
  if state.panes.size ≥ 256 then .error (invalid "pane limit")
  else if !p.geometry.valid then .error (invalid "out of range leaf")
  else if state.panes.any (·.id == p.id) then .error (invalid s!"duplicate {p.id}")
  else match recordMeta state p with
    | .error e => .error e
    | .ok next =>
      match z with
      | some layer =>
        if next.floating.any (·.z == layer) then .error (invalid "duplicate z position")
        else .ok (none, { next with floating := next.floating.push ⟨p, layer⟩ })
      | none => .ok (some (.pane p), next)

/-- Remove floating leaves and check each remaining split against its parent's rectangle. -/
private def partition (stack : Array LayoutPane) (cell : Cell) : Nat → Check (Option Tile)
  | 0 => throw (invalid "nesting limit")
  | depth + 1 =>
    match cell with
    | .leaf p z => visit p (z.orElse fun _ => stack.findIdx? (· == p))
    | .branch g across cells => do
      if !(g.valid && cells.size ≥ 2) then throw (invalid "bad split size or arity")
      else
        let children ← cells.toList.foldlM (fun out child => do
          match ← partition stack child depth with
          | some tile => return out.push tile
          | none => return out) #[]
        if children.isEmpty then return none
        else if !covers g across (children.map Tile.bounds) then throw (invalid "gap or overlap")
        else if h : children.size = 1 then return some children[0]
        else return some (.split g across children)

/-- Check coverage from a chosen base after duplicate positions have been excluded. -/
private def contiguous (indexes : Array Nat) (base : Nat) : Bool :=
  indexes.all fun n => n ≥ base && n < base + indexes.size

/-- Dispatch to the JSON or checksummed legacy layout parser. -/
private def parseSource (s : String) : Except Error (Bool × Cell × Array LayoutPane) := do
  if s.startsWith "{" then
    return (true, ← parseJson s, #[])
  else
    let (tree, stack) ← parseLegacy s
    return (false, tree, stack)

/-- Reconcile the wire format, geometry and global pane inventory before exposing a layout. -/
private def assemble (s : String) : Except Error Layout := do
  if s.utf8ByteSize > 65536 then throw (invalid "byte limit")
  else
    let (isJson, tree, stack) ← parseSource s
    let (tiles, state) ← (partition stack tree 32).run {}
    let validFloat := isJson || state.floating.size == stack.size
    let validOrigin := match tiles with
      | some t => t.bounds.left == 0 && t.bounds.top == 0
      | none => true
    let validIdx := match state.indexes.min? with
      | some base => contiguous state.indexes base
      | none => true
    let validOrder := contiguous state.recent 0 && contiguous (state.floating.map (·.z)) 0
    if !validFloat then throw (invalid "unmatched floating suffix")
    else if !validOrigin then throw (invalid "nonzero tiled origin")
    else if !validIdx then throw (invalid "noncontiguous pane indexes")
    else if !validOrder then throw (invalid "noncontiguous focus or stacking order")
    else return ⟨if isJson then .json else .legacy, tiles,
      state.floating.qsort (·.z < ·.z), state.panes, s⟩

/-- Geometric validity invariant for every node in a tiled partition tree. -/
inductive Tile.Valid : Tile → Prop where
  /-- Leaf rectangle passes {name}`Geometry.valid`. -/
  | pane {p : LayoutPane} (valid : p.geometry.valid = true) : Tile.Valid (.pane p)
  /-- Split node has valid bounds, at least two children, separator-exact coverage, and valid
  children. -/
  | split {g : Geometry} {across : Bool} {children : Array Tile}
      (valid : g.valid = true) (arity : children.size ≥ 2)
      (covered : covers g across (children.map Tile.bounds) = true)
      (childrenValid : ∀ c ∈ children.toList, Tile.Valid c) :
      Tile.Valid (.split g across children)

/-- A successful decode exposes a nonempty set of distinct, bounded pane rectangles.
Further bounds and partition checks are performed during assembly. -/
@[expose] def WellFormed (layout : Layout) : Prop :=
  layout.panes.size > 0 ∧ (layout.panes.toList.map (·.id)).Nodup ∧
    ∀ p ∈ layout.panes.toList, p.geometry.valid = true

/-- Check the observable inventory invariant on the exposed pane records. -/
instance (layout : Layout) : Decidable layout.WellFormed := by
  unfold WellFormed
  infer_instance

/-- Decode one complete native layout with at most 256 panes and 32 cell levels.
The legacy checksum covers the full payload, including any floating suffix. -/
def parse (source : String) : Except Error Layout := assemble source

end Layout
end Tmux
