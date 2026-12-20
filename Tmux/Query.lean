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
  /-- Subprocesses on a successful compound observation. -/
  launches : Nat
  /-- Worst-case process count including hook fallback (1 + 4) and the one allowed retry (× 2). -/
  maximumLaunches : Nat
  /-- Minimum stable daemon release. -/
  minimum : Version
deriving Repr

/-- Explain the complete acquisition profile without running it. -/
public def explain {α : Type} (query : Query α) : Explanation :=
  let fields := Format.sessions.fields ++ Format.windows.fields ++ Format.panes.fields ++
    Format.clients.fields
  let (order, step) := match query with
    | .panes _ => ("first occurrence of each physical pane", "evaluate pane predicate")
    | .sessions _ => ("session listing order", "evaluate session predicate")
    | .windows _ => ("first occurrence of each physical window", "evaluate window predicate")
    | .clients _ => ("attached client listing order", "evaluate client predicate")
  { scope := "complete server snapshot"
    fields := fields.toList.eraseDups.toArray
    relations := #["session window links", "window panes", "client session"]
    order
    localSteps := #["check links", "deduplicate", step]
    remoteSteps := #[]
    launches := 1
    maximumLaunches := 10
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

/-- Validate an unsigned 32-bit integer predicate threshold. -/
private def uint32Lit (path : String) (n : Nat) : Except Error String := do
  if n > 4294967295 then throw (.invalid s!"{path}: number out of range")
  return toString n

/-- Validate a decoded JSON number as an unsigned 32-bit threshold. -/
private def uint32Num (path : String) (n : Int) : Except Error Nat := do
  if n < 0 || n > 4294967295 then throw (.invalid s!"{path}[2]: number out of range")
  return n.toNat

/-- Emit one binary operator node over two child encoders. -/
private def emitBin (op : String) (l r : String) : String :=
  "[" ++ quote op ++ "," ++ l ++ "," ++ r ++ "]"

/-- Emit one unary negation node. -/
private def emitNeg (inner : String) : String :=
  "[\"negate\"," ++ inner ++ "]"

/-- Emit a closed pane predicate with bounded nesting and node budget. -/
private def emitPane (path : String) (p : PanePred) : Nat → Visit String
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    match p with
    | .textEq f t => return triple "textEq" f.token (← literal path t)
    | .textPrefix f t => return triple "textPrefix" f.token (← literal path t)
    | .textContains f t => return triple "textContains" f.token (← literal path t)
    | .natAtLeast f n => return triple "natAtLeast" f.token (← uint32Lit path n)
    | .natAtMost f n => return triple "natAtMost" f.token (← uint32Lit path n)
    | .boolIs f v => return triple "boolIs" f.token (toString v)
    | .windowId wid => return triple "windowId" "windowId" (← uint32Lit path wid.value)
    | .sessions q t => return triple "sessions" (quantifierName q) (← literal path t)
    | .links q v => return triple "links" (quantifierName q) (toString v)
    | .clients q t => return triple "clients" (quantifierName q) (← literal path t)
    | .both a b => do
      let l ← emitPane (path ++ "[1]") a depth
      let r ← emitPane (path ++ "[2]") b depth
      return emitBin "both" l r
    | .either a b => do
      let l ← emitPane (path ++ "[1]") a depth
      let r ← emitPane (path ++ "[2]") b depth
      return emitBin "either" l r
    | .negate a => return emitNeg (← emitPane (path ++ "[1]") a depth)

/-- Emit a closed session predicate with bounded nesting and node budget. -/
private def emitSession (path : String) (p : SessionPred) : Nat → Visit String
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    match p with
    | .nameEq t => return triple "nameEq" "name" (← literal path t)
    | .namePrefix t => return triple "namePrefix" "name" (← literal path t)
    | .nameContains t => return triple "nameContains" "name" (← literal path t)
    | .links q v => return triple "links" (quantifierName q) (toString v)
    | .clients q t => return triple "clients" (quantifierName q) (← literal path t)
    | .both a b => do
      let l ← emitSession (path ++ "[1]") a depth
      let r ← emitSession (path ++ "[2]") b depth
      return emitBin "both" l r
    | .either a b => do
      let l ← emitSession (path ++ "[1]") a depth
      let r ← emitSession (path ++ "[2]") b depth
      return emitBin "either" l r
    | .negate a => return emitNeg (← emitSession (path ++ "[1]") a depth)

/-- Emit a closed window predicate with bounded nesting and node budget. -/
private def emitWindow (path : String) (p : WindowPred) : Nat → Visit String
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    match p with
    | .textEq f t => return triple "textEq" f.token (← literal path t)
    | .textPrefix f t => return triple "textPrefix" f.token (← literal path t)
    | .textContains f t => return triple "textContains" f.token (← literal path t)
    | .natAtLeast f n => return triple "natAtLeast" f.token (← uint32Lit path n)
    | .natAtMost f n => return triple "natAtMost" f.token (← uint32Lit path n)
    | .links q v => return triple "links" (quantifierName q) (toString v)
    | .panes q v => return triple "panes" (quantifierName q) (toString v)
    | .both a b => do
      let l ← emitWindow (path ++ "[1]") a depth
      let r ← emitWindow (path ++ "[2]") b depth
      return emitBin "both" l r
    | .either a b => do
      let l ← emitWindow (path ++ "[1]") a depth
      let r ← emitWindow (path ++ "[2]") b depth
      return emitBin "either" l r
    | .negate a => return emitNeg (← emitWindow (path ++ "[1]") a depth)

/-- Emit a closed client predicate with bounded nesting and node budget. -/
private def emitClient (path : String) (p : ClientPred) : Nat → Visit String
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    match p with
    | .nameEq t => return triple "nameEq" "name" (← literal path t)
    | .namePrefix t => return triple "namePrefix" "name" (← literal path t)
    | .nameContains t => return triple "nameContains" "name" (← literal path t)
    | .attached v => return triple "attached" "attached" (toString v)
    | .sessionNamePrefix t => return triple "sessionNamePrefix" "session" (← literal path t)
    | .both a b => do
      let l ← emitClient (path ++ "[1]") a depth
      let r ← emitClient (path ++ "[2]") b depth
      return emitBin "both" l r
    | .either a b => do
      let l ← emitClient (path ++ "[1]") a depth
      let r ← emitClient (path ++ "[2]") b depth
      return emitBin "either" l r
    | .negate a => return emitNeg (← emitClient (path ++ "[1]") a depth)

/-- Save a pane, session, window or client request as compact v1 JSON. Bounds are 32 levels,
255 nodes, 4096 bytes per literal, 32-bit unsigned thresholds and 65536 total UTF-8 bytes. -/
public def encode {α : Type} : Query α → Except Error String
  | .panes p => finish "pane" ((emitPane "$.pred" p 32).run 0)
  | .sessions p => finish "session" ((emitSession "$.pred" p 32).run 0)
  | .windows p => finish "window" ((emitWindow "$.pred" p 32).run 0)
  | .clients p => finish "client" ((emitClient "$.pred" p 32).run 0)
where
  finish (model : String) (encoded : Except Error (String × Nat)) : Except Error String := do
    let (body, _) ← encoded
    let result := "{\"v\":1,\"model\":" ++ quote model ++ ",\"pred\":" ++ body ++ "}"
    if result.utf8ByteSize > 65536 then throw (.invalid "$: byte limit")
    return result

/-- Check all request limits before starting an observation. -/
public def validate {α : Type} (query : Query α) : Except Error Unit :=
  (encode query).map fun _ => ()

/-- Accept only the supported wire names for to-many predicates. -/
private def quantifier (path name : String) : Except Error Quantifier :=
  match name with
  | "some" => .ok .some
  | "every" => .ok .every
  | "none" => .ok .none
  | _ => .error (.invalid s!"{path}[1]: unknown quantifier")

/-- Parse the common v1 JSON query envelope and return the raw predicate AST node. -/
private def decodeEnvelope (expectedModel source : String) : Except Error Value := do
  let .object fields ← parse source | throw (.invalid "$: expected object")
  unless fields.size == 3 && fields.all (fun pair => ["v", "model", "pred"].contains pair.1) do
    throw (.invalid "$: expected exactly v, model and pred")
  let read := fun key => (fields.find? (·.1 == key)).map Prod.snd
  let some (.number 1) := read "v" | throw (.invalid "$.v: expected version 1")
  let some (.text m) := read "model" | throw (.invalid "$.model: expected string")
  unless m == expectedModel do throw (.invalid s!"$.model: expected {expectedModel}")
  let some pred := read "pred" | throw (.invalid "$.pred: missing predicate")
  return pred

/-- Build typed pane constructors from validated JSON operator and field tokens. -/
private def decodePanePred (path : String) (value : Value) : Nat → Visit PanePred
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    let .array items := value | throw (.invalid s!"{path}: expected predicate array")
    match items.toList with
    | [.text "textEq", .text "title", .text t] => return .textEq .title t
    | [.text "textPrefix", .text "title", .text t] => return .textPrefix .title t
    | [.text "textContains", .text "title", .text t] => return .textContains .title t
    | [.text op, .text f, .number n] =>
      let val ← uint32Num path n
      match op, f with
      | "natAtLeast", "width" => return .natAtLeast .width val
      | "natAtLeast", "height" => return .natAtLeast .height val
      | "natAtMost", "width" => return .natAtMost .width val
      | "natAtMost", "height" => return .natAtMost .height val
      | "windowId", "windowId" => return .windowId ⟨val⟩
      | _, _ => throw (.invalid s!"{path}[1]: unknown numeric operator or field")
    | [.text "boolIs", .text "active", .flag v] => return .boolIs .active v
    | [.text "boolIs", .text "dead", .flag v] => return .boolIs .dead v
    | [.text "sessions", .text q, .text t] => return .sessions (← quantifier path q) t
    | [.text "links", .text q, .flag v] => return .links (← quantifier path q) v
    | [.text "clients", .text q, .text t] => return .clients (← quantifier path q) t
    | [.text "both", a, b] =>
      return .both (← decodePanePred (path ++ "[1]") a depth)
        (← decodePanePred (path ++ "[2]") b depth)
    | [.text "either", a, b] =>
      return .either (← decodePanePred (path ++ "[1]") a depth)
        (← decodePanePred (path ++ "[2]") b depth)
    | [.text "negate", a] => return .negate (← decodePanePred (path ++ "[1]") a depth)
    | _ => throw (.invalid s!"{path}: unknown operator, field, type or arity")

/-- Build typed session constructors from validated JSON operator tokens. -/
private def decodeSessionPred (path : String) (value : Value) : Nat → Visit SessionPred
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    let .array items := value | throw (.invalid s!"{path}: expected predicate array")
    match items.toList with
    | [.text "nameEq", .text "name", .text t] => return .nameEq t
    | [.text "namePrefix", .text "name", .text t] => return .namePrefix t
    | [.text "nameContains", .text "name", .text t] => return .nameContains t
    | [.text "links", .text q, .flag v] => return .links (← quantifier path q) v
    | [.text "clients", .text q, .text t] => return .clients (← quantifier path q) t
    | [.text "both", a, b] =>
      return .both (← decodeSessionPred (path ++ "[1]") a depth)
        (← decodeSessionPred (path ++ "[2]") b depth)
    | [.text "either", a, b] =>
      return .either (← decodeSessionPred (path ++ "[1]") a depth)
        (← decodeSessionPred (path ++ "[2]") b depth)
    | [.text "negate", a] => return .negate (← decodeSessionPred (path ++ "[1]") a depth)
    | _ => throw (.invalid s!"{path}: unknown operator, field, type or arity")

/-- Build typed window constructors from validated JSON operator and field tokens. -/
private def decodeWindowPred (path : String) (value : Value) : Nat → Visit WindowPred
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    let .array items := value | throw (.invalid s!"{path}: expected predicate array")
    match items.toList with
    | [.text "textEq", .text "name", .text t] => return .textEq .name t
    | [.text "textPrefix", .text "name", .text t] => return .textPrefix .name t
    | [.text "textContains", .text "name", .text t] => return .textContains .name t
    | [.text op, .text f, .number n] =>
      let val ← uint32Num path n
      match op, f with
      | "natAtLeast", "width" => return .natAtLeast .width val
      | "natAtLeast", "height" => return .natAtLeast .height val
      | "natAtMost", "width" => return .natAtMost .width val
      | "natAtMost", "height" => return .natAtMost .height val
      | _, _ => throw (.invalid s!"{path}[1]: unknown numeric operator or field")
    | [.text "links", .text q, .flag v] => return .links (← quantifier path q) v
    | [.text "panes", .text q, .flag v] => return .panes (← quantifier path q) v
    | [.text "both", a, b] =>
      return .both (← decodeWindowPred (path ++ "[1]") a depth)
        (← decodeWindowPred (path ++ "[2]") b depth)
    | [.text "either", a, b] =>
      return .either (← decodeWindowPred (path ++ "[1]") a depth)
        (← decodeWindowPred (path ++ "[2]") b depth)
    | [.text "negate", a] => return .negate (← decodeWindowPred (path ++ "[1]") a depth)
    | _ => throw (.invalid s!"{path}: unknown operator, field, type or arity")

/-- Build typed client constructors from validated JSON operator tokens. -/
private def decodeClientPred (path : String) (value : Value) : Nat → Visit ClientPred
  | 0 => throw (.invalid s!"{path}: predicate too deep")
  | depth + 1 => do
    visit path
    let .array items := value | throw (.invalid s!"{path}: expected predicate array")
    match items.toList with
    | [.text "nameEq", .text "name", .text t] => return .nameEq t
    | [.text "namePrefix", .text "name", .text t] => return .namePrefix t
    | [.text "nameContains", .text "name", .text t] => return .nameContains t
    | [.text "attached", .text "attached", .flag v] => return .attached v
    | [.text "sessionNamePrefix", .text "session", .text t] => return .sessionNamePrefix t
    | [.text "both", a, b] =>
      return .both (← decodeClientPred (path ++ "[1]") a depth)
        (← decodeClientPred (path ++ "[2]") b depth)
    | [.text "either", a, b] =>
      return .either (← decodeClientPred (path ++ "[1]") a depth)
        (← decodeClientPred (path ++ "[2]") b depth)
    | [.text "negate", a] => return .negate (← decodeClientPred (path ++ "[1]") a depth)
    | _ => throw (.invalid s!"{path}: unknown operator, field, type or arity")

/-- Validate one complete v1 pane request JSON document. -/
public def decode (source : String) : Except Error (Query Pane) := do
  let pred ← decodeEnvelope "pane" source
  let (result, _) ← (decodePanePred "$.pred" pred 32).run 0
  return .panes result

/-- Validate one complete v1 session request JSON document. -/
public def decodeSessions (source : String) : Except Error (Query Session) := do
  let pred ← decodeEnvelope "session" source
  let (result, _) ← (decodeSessionPred "$.pred" pred 32).run 0
  return .sessions result

/-- Validate one complete v1 window request JSON document. -/
public def decodeWindows (source : String) : Except Error (Query Window) := do
  let pred ← decodeEnvelope "window" source
  let (result, _) ← (decodeWindowPred "$.pred" pred 32).run 0
  return .windows result

/-- Validate one complete v1 client request JSON document. -/
public def decodeClients (source : String) : Except Error (Query AttachedClient) := do
  let pred ← decodeEnvelope "client" source
  let (result, _) ← (decodeClientPred "$.pred" pred 32).run 0
  return .clients result

end Tmux.Query
