import Lean

/-! Require declaration and module docs in all Lean sources, including scripts and tests.
The compiler checks references in Verso docstrings during normal elaboration. -/

open Lean Parser System

/-- Retain the original text of a comment, including a closing delimiter. -/
private def original (stx : Syntax) : String :=
  ((stx.getSubstring? false false).map (·.toString)).getD ""

/-- Refuse absent doc comments and comments with whitespace alone. -/
private def emptyDoc (stx : Syntax) : Bool :=
  stx.isNone || ((original stx).drop 3 |>.dropEnd 2 |>.trimAscii).isEmpty

/-- Locate an undocumented item at the actual declaration or field. -/
private def problem (ctx : InputContext) (stx : Syntax) (what : String) : String :=
  let line := ctx.fileMap.toPosition (stx.getPos?.getD 0)
  s!"{ctx.fileName}:{line.line} missing {what} documentation"

/-- Check the declaration modifiers and the docs attached to individual members. -/
private def missing (ctx : InputContext) (cmd : Syntax) : Array String := Id.run do
  let mut issues := #[]
  let decl := cmd[1]
  if emptyDoc cmd[0][0] then
    issues := issues.push (problem ctx decl "declaration")
  if [``Command.«inductive», ``Command.«coinductive», ``Command.classInductive].contains
      decl.getKind then
    for ctor in decl[4].getArgs do
      if emptyDoc ctor[0] && emptyDoc ctor[2][0] then
        issues := issues.push (problem ctx ctor "constructor")
  if decl.isOfKind ``Command.«structure» && !decl[4].isNone then
    let ctor := decl[4][1]
    if !ctor.isNone && emptyDoc ctor[0][0][0] then
      issues := issues.push (problem ctx ctor "constructor")
    for field in decl[4][2][0].getArgs do
      if emptyDoc field[0][0] then issues := issues.push (problem ctx field "field")
  return issues

/-- Use Lean's parser so comment examples, attributes and strings cannot satisfy coverage. -/
private def inspectFile (env : Environment) (name text : String) : IO (Nat × Array String) := do
  let ctx := mkInputContext text name
  let (_, start, messages) ← parseHeader ctx
  if messages.hasErrors then throw (IO.userError s!"unable to parse imports in {name}")
  let mut state := start
  let mut moduleDoc := false
  let mut beforeDecl := true
  let mut count := 0
  let mut problems := #[]
  repeat
    let (cmd, next, errors) := parseCommand ctx { env, options := {} } state {}
    if errors.hasErrors then
      for m in errors.toList do IO.eprintln (← m.toString)
      throw (IO.userError s!"unable to parse {name}")
    if isTerminalCommand cmd then break
    state := next
    if beforeDecl && cmd.isOfKind ``Command.moduleDoc && !emptyDoc cmd then moduleDoc := true
    for node in cmd.topDown do
      if node.isOfKind ``Command.declaration then
        beforeDecl := false
        if node[1].isOfKind ``Command.«example» then continue
        count := count + 1
        problems := problems ++ missing ctx node
  if !moduleDoc then problems := problems.push s!"{name} missing module documentation"
  return (count, problems)

/-- Enumerate files from each source root, including files still under development. -/
private def sources : IO (Array FilePath) := do
  let mut files : Array FilePath := #["Tmux.lean"]
  for dir in ["Tmux", "Tests", "scripts", "Examples", "docbuild"] do
    files := files ++ (← FilePath.walkDir dir).filter (·.extension == some "lean")
  return files.qsort (·.toString < ·.toString)

/-- Check the mechanical part of the style guide without rewriting source or comments. -/
private def style (name text : String) : Array String := Id.run do
  let limit := if name.startsWith "Examples/" then 80 else 100
  let mut issues := #[]
  if !text.endsWith "\n" then issues := issues.push s!"{name} missing final newline"
  for (line, n) in (text.splitOn "\n").zipIdx 1 do
    let issue := if line.contains '\t' then "tab"
      else if line.trimAsciiEnd.toString != line then "trailing whitespace"
      else if line.length > limit then s!"more than {limit} characters"
      else ""
    unless issue.isEmpty do issues := issues.push s!"{name}:{n} {issue}"
  return issues

/-- Exercise the coverage rules on source strings, including empty and misplaced comments. -/
private def selfTest (env : Environment) : IO Unit := do
  let bad := String.ofList (List.replicate 101 'x') ++ "\nx \n\tx"
  unless (style "fixture" bad).size == 4 do throw (IO.userError "missed a style violation")
  let fixtures := [
    ("def test := \"/-- fake -/\"", 2),
    ("/-!  -/\n/--  -/\nprivate def test := 1", 2),
    ("/-- A value. -/\nprivate def test := 1\n/-! Later section. -/", 1),
    ("example : True := trivial\n/-! Later section. -/", 1),
    ("/-! Intro. -/\n/-- A value. -/\ndef test := 1\n/-! Later section. -/", 0),
    ("/-! Shapes. -/\n/-- A shape. -/\nstructure X where\n  private mk ::\n  n : Nat", 2),
    ("/-! Values. -/\n/-- A choice. -/\ninductive X where\n  | yes\n  /-- No. -/\n  | no", 1),
    ("/-! Helpers. -/\nmutual\n  private def f := 1\n  /-- Number. -/\n  def g := 2\nend", 1),
    ("/-! Scoped. -/\nset_option pp.all true in\nprivate def test := 1", 1),
    ("/-! Tests. -/\n/-- Checks a single case. -/\n@[inline] private def test := true", 0)]
  for (source, n) in fixtures do
    let (_, issues) ← inspectFile env "fixture" source
    unless issues.size == n do
      throw (IO.userError s!"expected {n} omissions in {source}, got {issues}")

/-- Report all omissions together so a contributor can resolve them in one pass. -/
private def audit (env : Environment) : IO Unit := do
  selfTest env
  let files ← sources
  let mut count := 0
  let mut problems := #[]
  for file in files do
    let source ← IO.FS.readFile file
    problems := problems ++ style file.toString source
    let (n, missing) ← inspectFile env file.toString source
    count := count + n
    problems := problems ++ missing
  IO.println s!"Checked {count} declarations in {files.size} files"
  if !problems.isEmpty then throw (IO.userError (String.intercalate "\n" problems.toList))

run_cmd do audit (← getEnv)
