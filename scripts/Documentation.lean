/-! Synchronize examples, check script coverage and follow guide and changelog links.
Run from the repository root. Only an explicit {lit}`--write` updates the marked fences. -/

open System

/-- A checked example paired with its source relative to the repository root. -/
private structure Example where
  /-- Path after the marker's opening word. -/
  path : String
  /-- Lean source or expected output, with a single final line ending. -/
  code : String

/-- Find each locally runnable example, including newly added ones. -/
private def loadExamples : IO (Array Example) := do
  let mut examples := #[]
  for path in ← FilePath.walkDir "Examples" do
    if path.extension == some "lean" then
      for file in [path, path.withExtension "expected"] do
        let text ← IO.FS.readFile file
        unless text.endsWith "\n" do throw (IO.userError s!"missing final newline in {file}")
        examples := examples.push (Example.mk file.toString text)
  return examples

/-- Copy source only between an explicit marker and the end of its Lean fence. -/
private def render (examples : Array Example) (md : String) :
    Except String (String × Array String) := do
  let mut out := #[]
  let mut used := #[]
  let mut opening : Option Example := none
  let mut skip := false
  for line in md.splitOn "\n" do
    if let some ex := opening then
      let kind := if ex.path.endsWith ".expected" then "text" else "lean"
      unless line == "```" ++ kind do throw s!"missing {kind} fence for {ex.path}"
      out := out.push line |>.push (ex.code.dropEnd 1).toString
      opening := none
      skip := true
    else if skip then
      if line == "```" then
        out := out.push line
        skip := false
    else
      out := out.push line
      if line.startsWith "<!-- example " then
        let ["<!--", "example", file, "-->"] := line.splitOn " "
          | throw s!"invalid example marker {line}"
        let some ex := examples.find? (·.path == file) | throw s!"unknown example {file}"
        used := used.push file
        opening := some ex
      if line == "```lean" then throw "Lean fence needs a complete example marker"
  if skip || opening.isSome then throw "unfinished example"
  return (String.intercalate "\n" out.toList, used)

/-- The guide uses ASCII headings. Strip punctuation but keep word separators and hyphens. -/
private def anchor (heading : String) : String :=
  ((heading.toLower.replace " " "-").toList.filter fun c =>
    c.isAlphanum || c == '-' || c == '_') |> String.ofList

/-- Ignore sample output and code when collecting local headings and references. -/
private def prose (source : String) : Array String := Id.run do
  let mut code := false
  let mut lines := #[]
  for line in source.splitOn "\n" do
    if line.startsWith "```" then code := !code
    else if !code then lines := lines.push line
  return lines

/-- Validate a repository-relative destination and any fragment on a Markdown page. -/
private def follow (page : FilePath) (url : String) : IO Bool := do
  if url.startsWith "https://" || url.startsWith "http://" then return true
  if url.isEmpty || url.startsWith "/" then return false
  let file :: parts := url.splitOn "#" | return false
  let dest := if file.isEmpty then page else page.parent.getD "." / file
  unless ← dest.pathExists do return false
  if parts.isEmpty then return true
  let [id] := parts | return false
  unless dest.extension == some "md" && !id.isEmpty do return false
  return (prose (← IO.FS.readFile dest)).any fun line =>
    line.startsWith "#" && anchor ((line.dropWhile (· == '#')).trimAscii.toString) == id

/-- Parse the guide's single-line destinations, including explicit reference labels. -/
private def links (text : String) : Except String (Array String) := do
  let lines := prose text
  let mut urls := #[]
  let mut labels := #[]
  for line in lines do
    if line.startsWith "[" && line.contains "]: " then
      let [label, url] := line.splitOn "]: " | throw s!"malformed link {line}"
      let id := (label.drop 1).toString
      if labels.contains id then throw s!"duplicate link label {id}"
      labels := labels.push id
      urls := urls.push url
    for rest in (line.splitOn "](").drop 1 do
      let url :: _ :: _ := rest.splitOn ")" | throw s!"unfinished link {line}"
      urls := urls.push url
  for line in lines do
    for rest in (line.splitOn "][").drop 1 do
      let id :: _ :: _ := rest.splitOn "]" | throw s!"unfinished label {line}"
      unless labels.contains id do throw s!"undefined link label {id}"
  return urls

/-- A current output file can still describe the wrong example. Check before rewriting. -/
private def checkPairs : List String → Except String Unit
  | [] => pure ()
  | [last] => throw s!"unpaired example marker {last}"
  | source :: output :: rest => do
    unless source.endsWith ".lean" && (FilePath.mk source).withExtension "expected" ==
        FilePath.mk output do
      throw s!"wrong example pair {source} and {output}"
    checkPairs rest

/-- Ensure every support program has an entry in the contributor's script guide. -/
private def inventory (files : Array FilePath) (urls : Array String) : Except String Unit := do
  for file in files do
    if file.extension == some "lean" || file.extension == some "txt" then
      unless urls.contains file.toString do throw s!"undocumented script or data file {file}"

/-- Keep the paths in diagnostics even when one document contains several examples. -/
private def checked {α} (file : FilePath) : Except String α → IO α
  | .ok value => pure value
  | .error msg => throw (IO.userError s!"{file}: {msg}")

/-- Extract the pinned Lean version (e.g. {lit}`4.37.1`) from {lit}`lean-toolchain`. -/
private def pinnedLeanVersion : IO String := do
  let raw := (← IO.FS.readFile "lean-toolchain").trimAscii.toString
  let [_, tag] := raw.splitOn ":v"
    | throw (IO.userError s!"unexpected lean-toolchain format: {raw}")
  if tag.isEmpty then throw (IO.userError "empty version in lean-toolchain")
  return tag

/-- Reject stale {lit}`Lean 4.XX` / {lit}`Lake 4.XX` / {lit}`v4.XX` / {lit}`reference/4.XX`
references that disagree with {lit}`lean-toolchain`. -/
private def checkToolchainRefs (pinned : String) (md : String) : Except String Unit := do
  let minor := String.intercalate "." ((pinned.splitOn ".").take 2)
  for line in md.splitOn "\n" do
    for marker in ["Lean 4.", "Lake 4.", "/v4.", "/reference/4."] do
      for rest in (line.splitOn marker).drop 1 do
        let rawDigits := (rest.takeWhile (fun c => c.isDigit || c == '.')).toString
        let digits := String.ofList (rawDigits.toList.reverse.dropWhile (· == '.') |>.reverse)
        let found := "4." ++ digits
        let ok := found == pinned || found == minor || found.startsWith (pinned ++ ".")
        unless digits.isEmpty || ok do
          throw s!"stale Lean toolchain reference '{found}' (expected {pinned})"

/-- Reject shell lifecycle prerequisites inside user-facing {lit}`console` blocks. -/
private def checkConsolePrereqs (md : String) : Except String Unit := do
  let banned := ["mktemp", "trap ", "unset TMUX", "tmux new-session", "tmux kill-server"]
  let mut inConsole := false
  for line in md.splitOn "\n" do
    if line == "```console" then inConsole := true
    else if line == "```" then inConsole := false
    else if inConsole then
      for pat in banned do
        if line.contains pat then
          throw s!"shell lifecycle prerequisite '{pat}' inside console block: {line}"

/-- Exercise stale source, missing examples, broken links and incomplete inventories offline. -/
private def selfTest : IO Unit := do
  let stale := "<!-- example Case -->\n```lean\nold\n```\n"
  let examples := #[Example.mk "Case" "fresh\n"]
  let (fixed, used) ← IO.ofExcept (render examples stale)
  let (again, second) ← IO.ofExcept (render examples fixed)
  unless fixed == stale.replace "old" "fresh" && used == #["Case"] && second == used &&
      again == fixed && !(render #[] stale).isOk &&
      !(render examples (stale.dropEnd 4).toString).isOk &&
      !(inventory #["Hidden.lean"] #[]).isOk &&
      !(links "[bad][missing]").isOk && !(links "[bad](file").isOk &&
      (checkToolchainRefs "4.37.1" "Use Lean 4.37.1 and Lake 4.37.").isOk &&
      !(checkToolchainRefs "4.37.1" "Use Lean 4.36.0.").isOk &&
      (checkConsolePrereqs "```console\n$ lake build\n```\n").isOk &&
      !(checkConsolePrereqs "```console\n$ tmux new-session -d\n```\n").isOk do
    throw (IO.userError "stale documentation escaped validation")
  let pair := ["First.lean", "First.expected"]
  unless (checkPairs (pair ++ ["Next.lean", "Next.expected"])).isOk &&
      !(checkPairs ["First.lean", "Next.expected"]).isOk &&
      !(checkPairs pair.reverse).isOk && !(checkPairs ["First.lean"]).isOk do
    throw (IO.userError "mismatched examples escaped validation")
  let file : FilePath := "README.md"
  if (← follow file "missing-path.lean") || (← follow file "#missing-heading") then
    throw (IO.userError "broken local link escaped validation")

/-- Check every guide first. Write only synchronized pages after all links and markers pass. -/
def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--write"] do throw (IO.userError "usage: [--write]")
  selfTest
  let pinned ← pinnedLeanVersion
  let examples ← loadExamples
  let mut pages : Array FilePath := #["README.md", "CHANGELOG.md", "AGENTS.md", "scripts/README.md"]
  for dir in ["docs", ".github"] do
    -- The pages of libtmux.org link by web address, which its own build checks.
    pages := pages ++ (← FilePath.walkDir dir).filter fun path =>
      path.extension == some "md" && !path.toString.startsWith "docs/pages/"
  let mut used := #[]
  let mut total := 0
  let mut changed := #[]
  for file in pages do
    let md ← IO.FS.readFile file
    let (fixed, names) ← checked file (render examples md)
    checked file (checkPairs names.toList)
    if file.toString == "README.md" then
      for task in ["First", "Query", "Commands", "Control"] do
        let path := s!"Examples/{task}.lean"
        unless names.count path == 1 do
          throw (IO.userError s!"README.md: expected one example marker for {path}")
    used := used ++ names
    if fixed != md then changed := changed.push (file, fixed)
    let urls ← checked file (links fixed)
    if file.toString != "CHANGELOG.md" then
      checked file (checkToolchainRefs pinned fixed)
    if file.toString == "README.md" || file.toString.startsWith "docs/" then
      checked file (checkConsolePrereqs fixed)
    total := total + urls.size
    for url in urls do
      unless ← follow file url do throw (IO.userError s!"{file}: unresolved link {url}")
    if file.toString == "scripts/README.md" then
      let paths := (← FilePath.readDir "scripts").map (FilePath.mk ·.fileName)
      checked file (inventory paths urls)
  for ex in examples do
    unless used.contains ex.path do throw (IO.userError s!"no guide includes {ex.path}")
  for (page, body) in changed do
    unless args == ["--write"] do
      let fix := "lean --run scripts/Documentation.lean --write"
      throw (IO.userError s!"{page}: stale example, run {fix}")
    IO.FS.writeFile page body
    IO.println s!"Updated {page}"
  IO.println s!"Checked {used.size} fences and {total} link targets in {pages.size} pages"
