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
  ⟨"new-session", "new", "AdDEPX", "ceFfnstxy"⟩,
  ⟨"new-window", "neww", "abdEkPS", "ceFnt"⟩,
  ⟨"new-pane", "newp", "dOP", "Ft"⟩,
  ⟨"split-window", "splitw", "bdfhIPvZ", "ceFlpt"⟩,
  ⟨"break-pane", "breakp", "abdP", "Fnst"⟩,
  ⟨"resize-pane", "resizep", "DLMRTUZ", "txy"⟩,
  ⟨"resize-window", "resizew", "aADLRU", "txy"⟩,
  ⟨"swap-pane", "swapp", "dDUZ", "st"⟩,
  ⟨"swap-window", "swapw", "d", "st"⟩,
  ⟨"respawn-pane", "respawnp", "Ek", "cet"⟩,
  ⟨"respawn-window", "respawnw", "Ek", "cet"⟩,
  ⟨"select-layout", "selectl", "", "t"⟩,
  ⟨"select-pane", "selectp", "de", "Tt"⟩,
  ⟨"select-window", "selectw", "lnpT", "t"⟩,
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
  ⟨"rotate-window", "rotatew", "DUZ", "t"⟩,
  ⟨"has-session", "has", "", "t"⟩,
  ⟨"send-keys", "send", "FHKlMRX", "cNt"⟩,
  ⟨"copy-mode", "", "dekHMqSu", "st"⟩,
  ⟨"bind-key", "bind", "nr", "NT"⟩,
  ⟨"unbind-key", "unbind", "anq", "T"⟩,
  ⟨"show-hooks", "", "gpw", "t"⟩,
  ⟨"set-hook", "", "agpRuw", "t"⟩,
  ⟨"show-options", "show", "AgHpqsvw", "t"⟩,
  ⟨"set-option", "set", "aFgopqsuUw", "t"⟩,
  ⟨"set-window-option", "setw", "agoqu", "t"⟩,
  ⟨"show-environment", "showenv", "hgs", "t"⟩,
  ⟨"set-environment", "setenv", "Fhgru", "t"⟩,
  ⟨"capture-pane", "capturep", "CeFJNpPqT", "ESt"⟩,
  ⟨"clear-history", "clearhist", "H", "t"⟩,
  ⟨"pipe-pane", "pipep", "IOo", "t"⟩,
  ⟨"display-popup", "popup", "BCEkN", "bcdhsStTwxye"⟩,
  ⟨"wait-for", "wait", "ELSUlv", "Fw"⟩,
  ⟨"switch-client", "switchc", "EFlnprZ", "cOtT"⟩,
  ⟨"detach-client", "detach", "aP", "Est"⟩,
  ⟨"list-keys", "lsk", "1aN", "FPT"⟩,
  ⟨"list-panes", "lsp", "as", "Fft"⟩,
  ⟨"list-windows", "lsw", "a", "Fft"⟩,
  ⟨"list-clients", "lsc", "", "Ft"⟩,
  ⟨"list-sessions", "ls", "", "Ff"⟩,
  ⟨"display-message", "display", "ap", "tF"⟩,
  ⟨"run-shell", "run", "C", "t"⟩,
  ⟨"set-buffer", "setb", "a", "bn"⟩,
  ⟨"paste-buffer", "pasteb", "dpr", "bst"⟩,
  ⟨"load-buffer", "loadb", "w", "bt"⟩,
  ⟨"save-buffer", "saveb", "a", "b"⟩,
  ⟨"delete-buffer", "deleteb", "", "b"⟩,
  ⟨"show-buffer", "showb", "", "b"⟩,
  ⟨"list-buffers", "lsb", "", "Ff"⟩,
  ⟨"if-shell", "if", "F", "t"⟩]

-- Other native commands matter when deciding whether a prefix is unambiguous.
/-- Account for unexposed native commands when deciding whether a prefix is unique. -/
private def other : List String := [
  "attach-session", "choose-buffer", "choose-client", "choose-tree",
  "clear-prompt-history", "clock-mode", "command-prompt", "confirm-before",
  "customize-mode", "display-menu", "display-panes", "find-window", "kill-server",
  "last-pane", "last-window", "list-commands", "lock-client", "lock-server",
  "lock-session", "next-layout", "next-window", "previous-layout",
  "previous-window", "refresh-client", "send-prefix", "server-access",
  "show-messages", "show-prompt-history", "show-window-options", "source-file",
  "start-server", "suspend-client", "switch-mode"]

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
    let hex := (arg.take 4).toString.all fun c =>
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
        throw (.unsupported (.native .literalTitle) v)
  | "delete-buffer" => if p.has 'b' then v.require .deleteNamed
  | "set-buffer" =>
    if p.has 'n' then v.require .renameBuffer
    -- Since 3.7 tmux doubles backslashes on storage. In a rename, -b is a lookup.
    let dest := if p.has 'n' then 'n' else 'b'
    if v.atLeast (.stable 7) &&
        p.values.any (fun (flag, value) => flag == dest && value.contains '\\') then
      throw (.unsupported (.native .literalBufferName) v)
    -- tmux accepts zero bytes without creating a buffer or replacing the old contents.
    if p.operands == #[""] then throw (.invalid "empty buffer content")
  | "load-buffer" =>
    if v.atLeast (.stable 7) &&
        p.values.any (fun (flag, value) => flag == 'b' && value.contains '\\') then
      throw (.unsupported (.native .literalBufferName) v)
  | "select-layout" =>
    let #[arg] := p.operands | throw (.invalid "one explicit layout required")
    layout v arg literal
  | "new-pane" =>
    if !v.atLeast (.stable 7) then throw (.unsupported (.native .floatingPanes) v)
    if p.has 'O' then requireModal v
  | "capture-pane" =>
    if p.has 'T' then v.require .trimCapture
    if p.has 'F' then v.require .lineFlags
  | "list-keys" => if p.has 'F' then v.require .keyFormat
  | "set-option" | "show-options" =>
    if p.has 'p' then
      let some opt := p.operands[0]? | throw (.invalid "pane option name required")
      let isPaneBorder :=
        (opt.startsWith "pane-border-sty" && "pane-border-style".startsWith opt) ||
        (opt.startsWith "pane-a" && "pane-active-border-style".startsWith opt)
      if isPaneBorder then v.require .paneBorder
  | "break-pane" => avoid v .breakName
  | "split-window" => if p.has 'p' then avoid v .splitPercent
  | "new-session" =>
    for (flag, arg) in p.values do
      if flag == 'n' || flag == 's' then name v arg
  | "new-window" =>
    if p.has 'E' && !v.atLeast (.stable 8) then
      throw (.unsupported (.native .newWindowEmpty) v)
    for (flag, arg) in p.values do
      if flag == 'n' || flag == 's' then name v arg
  | "rename-session" | "rename-window" =>
    for arg in p.operands do name v arg
  | "clear-history" =>
    if p.has 'H' && !v.atLeast (.stable 4) then
      throw (.unsupported (.native .clearHistoryHyperlink) v)
  | "copy-mode" =>
    if p.has 'd' && !v.atLeast (.stable 5) then
      throw (.unsupported (.native .copyModeDiscard) v)
    if p.has 'S' && !v.atLeast (.stable 6) then
      throw (.unsupported (.native .copyModeScroll) v)
    if p.has 'k' && !v.atLeast (.stable 8) then
      throw (.unsupported (.native .copyModeKey) v)
  | "respawn-pane" =>
    if p.has 'E' && !v.atLeast (.stable 8) then
      throw (.unsupported (.native .respawnPaneEmpty) v)
  | "respawn-window" =>
    if p.has 'E' && !v.atLeast (.stable 8) then
      throw (.unsupported (.native .respawnWindowEmpty) v)
  | "display-popup" =>
    if (p.has 'k' || p.has 'N') && !v.atLeast (.stable 6) then
      throw (.unsupported (.native .displayPopupFlags) v)
  | "wait-for" =>
    if (p.has 'E' || p.has 'F' || p.has 'l' || p.has 'v' || p.has 'w') &&
        !v.atLeast (.stable 8) then
      throw (.unsupported (.native .waitForOptions) v)
  | "switch-client" =>
    if p.has 'O' && !v.atLeast (.stable 7) then
      throw (.unsupported (.native .switchClientOverlay) v)
  | "send-keys" =>
    if (p.has 'c' || p.has 'K') && !v.atLeast (.stable 4) then
      throw (.unsupported (.native .sendKeysFlags) v)
  | _ => pure ()

/-- Validate non-empty argv, a non-empty non-option verb without control characters,
and absence of NUL bytes before either reviewed or unchecked dispatch. -/
private def checkBasic (words : Array String) : Except Error String := do
  let some verb := words[0]? | throw (.invalid "empty command")
  if verb.isEmpty then throw (.invalid "empty command verb")
  if verb.startsWith "-" then throw (.invalid "command verb cannot start with '-'")
  if verb.any (fun c => c.toNat < 32 || c.toNat == 127) then
    throw (.invalid "control character in command verb")
  if words.any (·.contains '\x00') then throw (.invalid "NUL in command argument")
  return verb

/-- Resolve intrinsic aliases and reviewed flags. Caller-authored shell, FORMAT and
hook program bodies remain opaque. Only library builders can supply nested conditions. -/
public def prepare (v : Version) (words : Array String) (literal := false) :
    Except Error (Array String) := do
  v.qualify
  let verb ← checkBasic words
  let spec ← resolve verb
  if literal && spec.verb == "if-shell" then throw (.invalid "nested conditional")
  let args := words.extract 1 words.size
  let p ← parse spec args
  if literal && spec.verb == "set-option" && p.has 'F' then
    throw (.invalid "unreviewed flag -F for set-option")
  if literal && spec.verb == "run-shell" && p.has 'C' then
    throw (.invalid "unreviewed flag -C for run-shell")
  requireFlags v spec.verb p literal
  return #[spec.verb] ++ args

/-- Validate daemon qualification and basic argv boundaries (non-empty command, non-empty
non-option verb without control characters, and no NUL bytes) without checking command
allowlists or feature guards. -/
public def prepareUnchecked (v : Version) (words : Array String) : Except Error (Array String) := do
  v.qualify
  let _ ← checkBasic words
  return words

end Tmux.Internal.Native
