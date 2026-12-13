module

public import Tmux.Support
public import Tmux.Layout

/-! Decode the reviewed argv subset before dispatch. The same check sees generated
commands, literal calls and every separate member of an operation group. -/

namespace Tmux.Internal.Native

/-- The native spellings and flag arities reviewed for one command. -/
private structure Spec where
  /-- Full name used for dispatch after alias resolution. -/
  verb : String
  /-- Exact native short name, or the empty string for a command without an alias. -/
  alias : String
  /-- Flags that may be combined without consuming a value. -/
  switches : String
  /-- Flags that consume the rest of a word or the next argument. -/
  values : String

-- Exclude server/client control and arbitrary nested command syntax at the public boundary.
/-- List the native commands whose argument boundaries the library understands. -/
private def specs : List Spec := [
  ⟨"new-session", "new", "dEP", "cFnsxy"⟩,
  ⟨"new-window", "neww", "abdP", "cFnt"⟩,
  ⟨"new-pane", "newp", "dOP", "Ft"⟩,
  ⟨"split-window", "splitw", "bdfhPvZ", "cFlpt"⟩,
  ⟨"break-pane", "breakp", "abdP", "Fnst"⟩,
  ⟨"select-layout", "selectl", "", "t"⟩,
  ⟨"select-pane", "selectp", "de", "Tt"⟩,
  ⟨"move-pane", "movep", "bdfhv", "lst"⟩,
  ⟨"join-pane", "joinp", "bdfhv", "lst"⟩,
  ⟨"rename-window", "renamew", "", "t"⟩,
  ⟨"rename-session", "rename", "", "t"⟩,
  ⟨"move-window", "movew", "abd", "st"⟩,
  ⟨"kill-window", "killw", "", "t"⟩,
  ⟨"kill-session", "", "", "t"⟩,
  ⟨"kill-pane", "killp", "", "t"⟩,
  ⟨"unlink-window", "unlinkw", "", "t"⟩,
  ⟨"link-window", "linkw", "abd", "st"⟩,
  ⟨"send-keys", "send", "Hl", "t"⟩,
  ⟨"show-hooks", "", "gpw", "t"⟩,
  ⟨"set-hook", "", "agpRuw", "t"⟩,
  ⟨"show-options", "show", "AgHpqsvw", "t"⟩,
  ⟨"set-option", "set", "agopqsuUw", "t"⟩,
  ⟨"set-window-option", "setw", "agoqu", "t"⟩,
  ⟨"capture-pane", "capturep", "CeFJNpPqT", "ESt"⟩,
  ⟨"list-keys", "lsk", "1aN", "FPT"⟩,
  ⟨"list-panes", "lsp", "as", "Fft"⟩,
  ⟨"list-windows", "lsw", "a", "Fft"⟩,
  ⟨"list-clients", "lsc", "", "Ft"⟩,
  ⟨"list-sessions", "ls", "", "Ff"⟩,
  ⟨"display-message", "display", "ap", "tF"⟩,
  ⟨"run-shell", "run", "", "t"⟩,
  ⟨"set-buffer", "setb", "a", "bn"⟩,
  ⟨"paste-buffer", "pasteb", "dpr", "bst"⟩,
  ⟨"delete-buffer", "deleteb", "", "b"⟩,
  ⟨"show-buffer", "showb", "", "b"⟩,
  ⟨"list-buffers", "lsb", "", "Ff"⟩,
  ⟨"if-shell", "if", "F", "t"⟩]

-- Other native commands matter when deciding whether a prefix is unambiguous.
/-- Account for unexposed native commands when deciding whether a prefix is unique. -/
private def other : List String := [
  "attach-session", "bind-key", "choose-buffer", "choose-client", "choose-tree",
  "clear-history", "clear-prompt-history", "clock-mode", "command-prompt",
  "confirm-before", "copy-mode", "customize-mode", "detach-client", "display-menu",
  "display-panes", "display-popup", "find-window", "has-session", "kill-server",
  "last-pane", "last-window", "list-commands", "load-buffer", "lock-client",
  "lock-server", "lock-session", "next-layout", "next-window", "pipe-pane",
  "previous-layout", "previous-window", "refresh-client", "resize-pane", "resize-window",
  "respawn-pane", "respawn-window", "rotate-window", "save-buffer", "select-window",
  "send-prefix", "server-access", "set-environment", "show-environment", "show-messages",
  "show-prompt-history", "show-window-options", "source-file", "start-server",
  "suspend-client", "swap-pane", "swap-window", "switch-client", "switch-mode",
  "unbind-key", "wait-for"]

/-- Resolve an exact command, intrinsic alias or unambiguous reviewed prefix. -/
private def resolve (name : String) : Except Error Spec := do
  let failed := Error.invalid "unreviewed or ambiguous tmux command"
  if name.isEmpty then throw failed
  if let some exact := specs.find? (fun s => s.verb == name || s.alias == name) then return exact
  if other.any (·.startsWith name) then throw failed
  let [spec] := specs.filter (·.verb.startsWith name) | throw failed
  return spec

/-- Preserve operands separately from flags so option-like input stays literal after {lit}`--`. -/
private structure Parts where
  /-- Switches encountered before positional parsing began. -/
  switches : List Char := []
  /-- Flag arguments, including values attached to a short flag. -/
  values : List (Char × String) := []
  /-- Positional words in their original order. -/
  operands : Array String := #[]

/-- Recognize a flag regardless of whether it consumes a following value. -/
private def Parts.has (p : Parts) (flag : Char) : Bool :=
  p.switches.contains flag || p.values.any (·.1 == flag)

/--
Separate clustered switches, attached values and positional data before checking eligibility.
-/
private def parse (spec : Spec) (args : Array String) : Except Error Parts := do
  let mut p : Parts := {}
  let mut positional := false
  let mut waiting := none
  for word in args do
    if let some key := waiting then
      p := { p with values := (key, word) :: p.values }
      waiting := none
    else if positional || !word.startsWith "-" || word == "-" then
      positional := true
      p := { p with operands := p.operands.push word }
    else if word == "--" then
      positional := true
    else
      let mut i := 1
      for flag in (word.drop 1).toString.toList do
        i := i + 1
        if spec.switches.contains flag then
          p := { p with switches := flag :: p.switches }
        else if spec.values.contains flag then
          let rest := (word.drop i).toString
          if rest.isEmpty then waiting := some flag
          else p := { p with values := (flag, rest) :: p.values }
          break
        else throw (.invalid s!"unreviewed flag -{flag} for {spec.verb}")
  if waiting.isSome then throw (.invalid s!"missing argument for {spec.verb} flag")
  return p

/-- Decline names with affected separators only on the defective native release. -/
private def name (v : Version) (s : String) : Except Error Unit := do
  if s.contains ':' || s.contains '.' then avoid v .separators

/-- Qualify the encoding before invoking either the library or native layout parser. -/
public def layoutSource (v : Version) (arg : String) : Except Error Layout := do
  v.qualify
  if arg.startsWith "{" then v.require .jsonLayout
  else
    let hex := (arg.take 4).toString.toList.all fun c =>
      c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')
    unless hex && (arg.drop 4).startsWith "," do v.require .rejectMissingChecksum
  Layout.parse arg

/-- Restrict literal calls to named layouts and require preflight for custom geometry. -/
private def layout (v : Version) (arg : String) (literal : Bool) : Except Error Unit := do
  if ["main-horizontal-mirrored", "main-vertical-mirrored"].contains arg then
    v.require .mirroredLayout
  else unless ["even-horizontal", "even-vertical", "main-horizontal", "main-vertical",
      "tiled"].contains arg do
    let _ ← layoutSource v arg
    if literal then throw (.invalid "custom layouts require Connection.applyLayout")

/-- Apply release rules to canonical flags and operands before staging a group. -/
private def requireFlags (v : Version) (verb : String) (p : Parts) (literal : Bool) :
    Except Error Unit := do
  match verb with
  | "select-pane" =>
    for (flag, value) in p.values do
      if flag == 'T' && ((v == .stable 7 && value.isEmpty) ||
          (v.atLeast (.stable 7) && value.contains '\\')) then
        throw (.unsupported "literal title" (toString v))
  | "delete-buffer" => if p.has 'b' then v.require .deleteNamed
  | "set-buffer" =>
    if p.has 'n' then v.require .renameBuffer
    -- Since 3.7 tmux doubles backslashes on storage. In a rename, -b is a lookup.
    let dest := if p.has 'n' then 'n' else 'b'
    if v.atLeast (.stable 7) &&
        p.values.any (fun (flag, value) => flag == dest && value.contains '\\') then
      throw (.unsupported "literal buffer name" (toString v))
    -- tmux accepts zero bytes without creating a buffer or replacing the old contents.
    if p.operands == #[""] then throw (.invalid "empty buffer content")
  | "select-layout" =>
    let #[arg] := p.operands | throw (.invalid "one explicit layout required")
    layout v arg literal
  | "new-pane" =>
    if !v.atLeast (.stable 7) then throw (.unsupported "floating panes" (toString v))
    if p.has 'O' then requireModal v
  | "capture-pane" =>
    if p.has 'T' then v.require .trimCapture
    if p.has 'F' then v.require .lineFlags
  | "list-keys" => if p.has 'F' then v.require .keyFormat
  | "set-option" | "show-options" =>
    if p.has 'p' then
      let some opt := p.operands[0]? | throw (.invalid "pane option name required")
      if ["pane-border-style", "pane-active-border-style"].any (·.startsWith opt) then
        v.require .paneBorder
  | "break-pane" => avoid v .breakName
  | "split-window" => if p.has 'p' then avoid v .splitPercent
  | "new-session" | "new-window" =>
    for (flag, arg) in p.values do
      if flag == 'n' || flag == 's' then name v arg
  | "rename-session" | "rename-window" =>
    for arg in p.operands do name v arg
  | _ => pure ()

/-- Resolve intrinsic aliases and reviewed flags. Caller-authored shell, FORMAT and
hook program bodies remain opaque. Only library builders can supply nested conditions. -/
public def prepare (v : Version) (words : Array String) (literal := false) :
    Except Error (Array String) := do
  v.qualify
  let some verb := words[0]? | throw (.invalid "empty command")
  if words.any (·.contains '\x00') then throw (.invalid "NUL in command argument")
  let spec ← resolve verb
  if literal && spec.verb == "if-shell" then throw (.invalid "nested conditional")
  let args := words.extract 1 words.size
  let p ← parse spec args
  requireFlags v spec.verb p literal
  return #[spec.verb] ++ args

end Tmux.Internal.Native
