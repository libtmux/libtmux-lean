import Lean
import Tmux.Pure
import Tmux
import Tmux.Control
import Tmux.Proofs

/-!
Read Lean's public module graph and render the declarations found by the compiler.
The caller in {lit}`scripts/Reference.lean` binds this data to a source and exporter revision.
-/

open Lean Meta Elab Command
namespace Reference

/-- Prefer the smallest supported import when a declaration has several paths. -/
private def roots := #[`Tmux.Pure, `Tmux, `Tmux.Control, `Tmux.Proofs]

/-- Follow only public imports, going backwards through Lean's topologically sorted modules. -/
private def exports (env : Environment) (root : Name) : NameSet := Id.run do
  let mut included := ({} : NameSet).insert root
  let modules := env.header.moduleNames.zip env.header.moduleData
  for (name, data) in modules.reverse do
    if included.contains name then
      for dependency in data.imports do
        if dependency.isExported && (`Tmux).isPrefixOf dependency.module then
          included := included.insert dependency.module
  return included

/-- Classify the declaration using compiler metadata. A projection is a field of its owner. -/
private def category (env : Environment) (info : ConstantInfo) : String := Id.run do
  let n := info.name
  if isInstanceCore env n then return "instance"
  if env.isProjectionFn n then return "field"
  match info with
  | .thmInfo _ => return "theorem"
  | .inductInfo _ => return if isStructure env n then "structure" else "inductive"
  | .ctorInfo _ => return "constructor"
  | .defnInfo value => return if value.hints.isAbbrev then "abbrev" else "def"
  | .opaqueInfo _ => return "opaque"
  | _ => return "generated"

/-- Preserve explicit, implicit, strict implicit and type class binders independently. -/
private def binding : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

/-- Retain native identifiers of referenced constants for the site's type links. -/
private def references (e : Expr) : Array String :=
  ((e.getUsedConstants.filter ((`Tmux).isPrefixOf ·)).map (·.toString)).qsort (· < ·)

/-- Render the expressions with the same local context as dependent later binders. -/
private def describeType (e : Expr) : MetaM Json := do
  return Json.mkObj [
    ("text", toJson (← ppExpr e).pretty),
    ("references", toJson (references e))]

/-- Print both Lean's complete signature and the types of its individual binders. -/
private def describe (info : ConstantInfo) : MetaM Json := do
  let signature ← PrettyPrinter.ppSignature info.name
  forallTelescope info.type fun xs result => do
    let args ← xs.mapM fun x => do
      let .fvar id := x | throwError "invalid binder in {info.name}"
      let decl ← id.getDecl
      let value ← decl.type.getOptParamDefault?.mapM fun e => do return (← ppExpr e).pretty
      return Json.mkObj [
        ("name", toJson decl.userName.eraseMacroScopes.toString),
        ("binding", toJson (binding decl.binderInfo)),
        ("type", ← describeType decl.type.consumeTypeAnnotations),
        ("default", toJson value)]
    return Json.mkObj [
      ("raw", toJson (signature.fmt.pretty 94)), ("binders", toJson args),
      ("universes", toJson (info.levelParams.map (·.toString))),
      ("result", ← describeType result)]

/-- Lean line numbers start at one. End columns are exclusive and measured in UTF-16. -/
private def location (origin : Name) (ranges : DeclarationRanges) : Json :=
  Json.mkObj [
    ("file", toJson (origin.toString.replace "." "/" ++ ".lean")),
    ("line", toJson ranges.range.pos.line), ("column", toJson ranges.range.charUtf16),
    ("selectionLine", toJson ranges.selectionRange.pos.line),
    ("selectionColumn", toJson ranges.selectionRange.charUtf16),
    ("endLine", toJson ranges.range.endPos.line), ("endColumn", toJson ranges.range.endCharUtf16)]

/-- Discard private and generated names before asking the pretty-printer for their types. -/
private def exclusion (info : ConstantInfo) (env : Environment) : Option String := Id.run do
  let n := info.name
  if isPrivateName n || !(env.setExporting true).contains n then return some "private"
  if n.isInternal || n.isImplementationDetail then return some "generated"
  if !(`Tmux).isPrefixOf n then return some "foreign"
  if (`Tmux.Internal).isPrefixOf n then return some "internal"
  if category env info == "generated" then return some "generated"
  return none

/-- Count each rejected declaration once and keep a fixed order in the evidence. -/
private def bump (counts : Std.TreeMap String Nat) (reason : String) : Std.TreeMap String Nat :=
  counts.insert reason (counts.getD reason 0 + 1)

/-- Export documented declarations and explicitly authored constructors under public roots. -/
private def collect : CommandElabM Json := do
  let env ← getEnv
  let available := roots.map fun r => (r, exports env r)
  let mut counts := {}
  let mut entries : Array (String × Json) := #[]
  for (name, info) in env.constants do
    let some ix := env.getModuleIdxFor? name | continue
    let some origin := env.header.moduleNames[ix.toNat]? | continue
    unless (`Tmux).isPrefixOf origin do continue
    if let some reason := exclusion info env then
      counts := bump counts reason
      continue
    let imports := (available.filter (·.2.contains origin)).map (·.1.toString)
    if imports.isEmpty then
      counts := bump counts "unreachable"
      continue
    let some docs ← findDocString? env name | do
      -- Compiler-generated cases, projections of instances and automatic structure constructors
      -- can share their source range with an authored declaration. DocLint checks the latter.
      counts := bump counts "synthetic"
      continue
    let some range ← findDeclarationRanges? name | throwError "missing source range for {name}"
    let signature ← liftTermElabM <| describe info
    entries := entries.push (name.toString, Json.mkObj [
      ("name", toJson name.toString), ("namespace", toJson name.getPrefix.toString),
      ("module", toJson origin.toString), ("imports", toJson imports),
      ("kind", toJson (category env info)), ("signature", signature),
      ("doc", toJson docs.trimAscii.toString), ("source", location origin range)])
  let ordered := entries.qsort (·.1 < ·.1)
  let removed := counts.toList.map fun (category, n) => (category, toJson n)
  return Json.mkObj [
    ("compiler", toJson Lean.versionString), ("compilerRevision", toJson Lean.githash),
    ("excluded", Json.mkObj removed), ("symbols", toJson (ordered.map Prod.snd))]

run_cmd do
  if let some target ← IO.getEnv "LIBTMUX_LEAN_DECLARATIONS" then
    let data ← collect
    IO.FS.writeFile target (data.compress ++ "\n")

end Reference
