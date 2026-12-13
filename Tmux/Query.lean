module

public import Tmux.Query.Predicate
public import Tmux.Format
import Tmux.Protocol.Json

/-! Lean query format v1. The wire grammar contains data only. Requests have a fixed
server-wide scope and preserve first occurrence order. -/

namespace Tmux.Query

open Internal.Json

/-- Predicted work for a pane fetch against an already established connection. -/
public structure Explanation where
  /-- Observation scope. -/
  scope : String
  /-- Actual FORMAT fields requested by the core profile. -/
  fields : Array String
  /-- Relationships available to the interpreter. -/
  relations : Array String
  /-- Order in the absence of an explicit caller sort. -/
  order : String
  /-- Operations performed after acquisition. -/
  localSteps : Array String
  /-- Any filtering delegated to tmux. -/
  remoteSteps : Array String
  /-- Subprocesses on a successful first observation. -/
  launches : Nat
  /-- Worst-case process count including the one allowed retry. -/
  maximumLaunches : Nat
  /-- Minimum stable daemon release. -/
  minimum : Version
deriving Repr

/-- Explain the complete acquisition profile without running it. -/
public def explain (_ : Query α) : Explanation :=
  let fields := Format.sessions.fields ++ Format.windows.fields ++ Format.panes.fields ++
    Format.clients.fields
  { scope := "complete server snapshot"
    fields := fields.toList.eraseDups.toArray
    relations := #["session window links", "window panes", "client session"]
    order := "first occurrence of each physical pane"
    localSteps := #["check links", "deduplicate", "evaluate pane predicate"]
    remoteSteps := #[]
    launches := 8
    maximumLaunches := 16
    minimum := Version.minimum }

/-- Choose the stable wire spelling of a relation quantifier. -/
private def quantifierName : Quantifier → String
  | .some => "some"
  | .every => "every"
  | .none => "none"

/-- Limit the UTF-8 size of a literal before quoting it in the request. -/
private def literal (path text : String) : Except Error String := do
  if text.utf8ByteSize > 4096 then throw (.invalid s!"{path}: literal too long")
  return quote text

/-- Encode one field comparison in the versioned predicate representation. -/
private def triple (op field value : String) : String :=
  "[" ++ quote op ++ "," ++ quote field ++ "," ++ value ++ "]"

/-- Share a node count across all branches of a request, including related rows. -/
private abbrev Visit := StateT Nat (Except Error)

/-- Fail at the path that exceeds the total predicate budget. -/
private def visit (path : String) : Visit Unit := do
  if (← get) ≥ 255 then throw (.invalid s!"{path}: too many predicates")
  modify (· + 1)

/-- Emit the closed predicate tree with a separate limit on nesting. -/
private def emit (path : String) (p : PanePred) : Nat → Visit String
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    match p with
    | .textEq f t => return triple "textEq" f.token (← literal path t)
    | .textPrefix f t => return triple "textPrefix" f.token (← literal path t)
    | .natAtLeast f n =>
      if n > 4294967295 then throw (.invalid s!"{path}: number out of range")
      return triple "natAtLeast" f.token (toString n)
    | .boolIs f v => return triple "boolIs" f.token (toString v)
    | .sessions q t => return triple "sessions" (quantifierName q) (← literal path t)
    | .links q v => return triple "links" (quantifierName q) (toString v)
    | .clients q t => return triple "clients" (quantifierName q) (← literal path t)
    | .both a b | .either a b =>
      let op := if p matches .both .. then "both" else "either"
      let left ← emit (path ++ "[1]") a depth
      let right ← emit (path ++ "[2]") b depth
      return "[" ++ quote op ++ "," ++ left ++ "," ++ right ++ "]"
    | .negate a => return "[\"negate\"," ++ (← emit (path ++ "[1]") a depth) ++ "]"

/-- Save a pane request as compact v1 JSON. Bounds are 32 predicate levels, 255 nodes,
4096 bytes per text literal, unsigned 32-bit thresholds and 65536 total UTF-8 bytes. -/
public def encode (query : Query Pane) : Except Error String := do
  let .panes p := query
  let (body, _) ← (emit "$.pred" p 32).run 0
  let result := "{\"v\":1,\"model\":\"pane\",\"pred\":" ++ body ++ "}"
  if result.utf8ByteSize > 65536 then throw (.invalid "$: byte limit")
  return result

/-- Check all request limits before starting an observation. -/
public def validate (query : Query α) : Except Error Unit :=
  match query with
  | .panes p => (encode (.panes p)).map fun _ => ()

/-- Accept only the supported wire names for to-many predicates. -/
private def quantifier (path name : String) : Except Error Quantifier :=
  match name with
  | "some" => .ok .some
  | "every" => .ok .every
  | "none" => .ok .none
  | _ => .error (.invalid s!"{path}[1]: unknown quantifier")

/-- Build typed constructors from the validated operator and field pair at each path. -/
private def decodePred (path : String) (value : Value) : Nat → Visit PanePred
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    let .array items := value | throw (.invalid s!"{path}: expected predicate array")
    match items.toList with
    | [.text "textEq", .text "title", .text t] => return .textEq .title t
    | [.text "textPrefix", .text "title", .text t] => return .textPrefix .title t
    | [.text "natAtLeast", .text f, .number n] =>
      if n < 0 || n > 4294967295 then throw (.invalid s!"{path}[2]: number out of range")
      match f with
      | "width" => return .natAtLeast .width n.toNat
      | "height" => return .natAtLeast .height n.toNat
      | _ => throw (.invalid s!"{path}[1]: expected a numeric field")
    | [.text "boolIs", .text "active", .flag v] => return .boolIs .active v
    | [.text "boolIs", .text "dead", .flag v] => return .boolIs .dead v
    | [.text "sessions", .text q, .text t] => return .sessions (← quantifier path q) t
    | [.text "links", .text q, .flag v] => return .links (← quantifier path q) v
    | [.text "clients", .text q, .text t] => return .clients (← quantifier path q) t
    | [.text "both", a, b] =>
      return .both (← decodePred (path ++ "[1]") a depth) (← decodePred (path ++ "[2]") b depth)
    | [.text "either", a, b] =>
      return .either (← decodePred (path ++ "[1]") a depth) (← decodePred (path ++ "[2]") b depth)
    | [.text "negate", a] => return .negate (← decodePred (path ++ "[1]") a depth)
    | _ => throw (.invalid s!"{path}: unknown operator, field, type or arity")

/-- Validate one complete v1 request, rejecting repeated keys, additional fields and
ill-typed operators. Neither a socket nor a live reference can appear in the document. -/
public def decode (source : String) : Except Error (Query Pane) := do
  let .object fields ← parse source | throw (.invalid "$: expected object")
  unless fields.size == 3 && fields.all (fun pair => ["v", "model", "pred"].contains pair.1) do
    throw (.invalid "$: expected exactly v, model and pred")
  let read := fun key => (fields.find? (·.1 == key)).map Prod.snd
  let some (.number 1) := read "v" | throw (.invalid "$.v: expected version 1")
  let some (.text "pane") := read "model" | throw (.invalid "$.model: expected pane")
  let some pred := read "pred" | throw (.invalid "$.pred: missing predicate")
  let (result, _) ← (decodePred "$.pred" pred 32).run 0
  return .panes result

end Tmux.Query
