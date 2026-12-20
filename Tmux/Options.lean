module

public import Tmux.Capture
import all Tmux.Scope

/-! Option scope and sparse session hooks. Absence differs from an empty local value. -/

public section
namespace Tmux
open Internal

/-- Where tmux stores an option. -/
inductive OptionScope where
  /-- Server option. -/
  | server
  /-- Default inherited by sessions. -/
  | globalSession
  /-- Local session override. -/
  | session (target : SessionRef)
  /-- Default inherited by windows. -/
  | globalWindow
  /-- Local window override. -/
  | window (target : WindowRef)
  /-- Local pane override. -/
  | pane (target : PaneRef)

/-- A hook default or a session-specific override. -/
inductive HookScope where
  /-- Global session defaults. -/
  | global
  /-- Hooks installed directly on a session. -/
  | session (target : SessionRef)

/-- Validated custom tmux hook event name free of slot brackets and spaces. -/
structure HookName where
  /-- Enforces bare hook name characters so index formatting ({lit}`name[0]`) stays unambiguous. -/
  private mk ::
  /-- Native hook token. -/
  name : String
deriving DecidableEq, Repr

/-- True for valid bare hook event name characters without a leading dash. -/
@[expose] def HookName.valid (s : String) : Bool :=
  let ok (c : Char) : Bool :=
    let n := c.toNat
    (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 45 || n == 95
  match s.toList with
  | [] => false
  | c :: rest => c != '-' && ok c && rest.all ok

/-- A named event. The program installed for it is explicit tmux syntax. -/
inductive Hook where
  /-- Selection change. -/
  | afterSelectPane
  /-- Creation of another pane. -/
  | afterSplitWindow
  /-- Capture command. -/
  | afterCapturePane
  /-- Display command. -/
  | afterDisplayMessage
  /-- Client attachment. -/
  | clientAttached
  /-- Client detachment. -/
  | clientDetached
  /-- Any validated tmux hook name ({lit}`Hook.named` or {lit}`Hook.checked`). -/
  | custom (name : HookName)
deriving DecidableEq, Repr

/-- Build a validated custom {name}`Hook` from a literal hook name. -/
def Hook.named (s : String) (_valid : HookName.valid s = true := by decide) : Hook :=
  .custom ⟨s⟩

/-- Validate a custom tmux hook name at runtime. -/
def Hook.checked (s : String) : Except Error Hook :=
  if HookName.valid s then .ok (.custom ⟨s⟩) else .error (.invalid "invalid tmux hook name")

/-- Full native event name. -/
def Hook.token : Hook → String
  | .afterSelectPane => "after-select-pane"
  | .afterSplitWindow => "after-split-window"
  | .afterCapturePane => "after-capture-pane"
  | .afterDisplayMessage => "after-display-message"
  | .clientAttached => "client-attached"
  | .clientDetached => "client-detached"
  | .custom h => h.name

/-- Validated tmux native or user ({lit}`@name`) option identifier. -/
structure OptionName where
  /-- Restricts identifiers to the native option character set shared with {lit}`validName`. -/
  private mk ::
  /-- Native option token. -/
  value : String
deriving DecidableEq, Repr

/-- True when characters form a valid option identifier body without leading dash. -/
@[expose] def OptionName.validBody : List Char → Bool
  | [] => false
  | c :: rest =>
    let ok (ch : Char) : Bool :=
      let n := ch.toNat
      (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) ||
        n == 45 || n == 95 || n == 46
    c != '-' && ok c && rest.all ok

/-- True when {lit}`name` matches tmux's valid native or {lit}`@user` option spelling. -/
@[expose] def OptionName.valid (name : String) : Bool :=
  match name.toList with
  | [] => false
  | ['@'] => false
  | '@' :: rest => OptionName.validBody rest
  | cs => OptionName.validBody cs

/-- Construct a statically verified custom {name}`OptionName`. -/
def OptionName.ofString (s : String) (_valid : OptionName.valid s = true := by decide) :
    OptionName :=
  ⟨s⟩

/-- Validate a custom option name at runtime. -/
def OptionName.checked (s : String) : Except Error OptionName :=
  if valid s then .ok ⟨s⟩ else .error (.invalid "expected one native option name")

/-- Value for {lit}`remain-on-exit`. -/
inductive RemainOnExit where
  /-- Close the pane when its command exits ({lit}`off`). -/
  | off
  /-- Keep the pane open when its command exits ({lit}`on`). -/
  | on
  /-- Keep the pane open only when its command exited nonzero ({lit}`failed`). -/
  | failed
  /-- Keep the pane open until a key is pressed ({lit}`key`, tmux 3.7+). -/
  | key
  /-- Keep the pane open after nonzero exit until a key is pressed ({lit}`failed-key`, tmux
  3.8+). -/
  | failedKey
deriving DecidableEq, Repr

/-- Value for {lit}`status`. -/
inductive StatusMode where
  /-- Hide the status line ({lit}`off`). -/
  | off
  /-- Show a single-line status bar ({lit}`on`). -/
  | on
  /-- Show a two-line status bar ({lit}`2`). -/
  | two
  /-- Show a three-line status bar ({lit}`3`). -/
  | three
  /-- Show a four-line status bar ({lit}`4`). -/
  | four
  /-- Show a five-line status bar ({lit}`5`). -/
  | five
deriving DecidableEq, Repr

/-- Position of the status bar ({lit}`status-position`). -/
inductive StatusPosition where
  /-- Render the status bar at the top ({lit}`top`). -/
  | top
  /-- Render the status bar at the bottom ({lit}`bottom`). -/
  | bottom
deriving DecidableEq, Repr

/-- Key binding style in copy mode ({lit}`mode-keys`). -/
inductive ModeKeys where
  /-- Emacs copy-mode bindings ({lit}`emacs`). -/
  | emacs
  /-- Vi copy-mode bindings ({lit}`vi`). -/
  | vi
deriving DecidableEq, Repr

/-- Typed common tmux option keys indexed by their value type. -/
inductive OptionKey : Type → Type where
  /-- Starting window index ({lit}`base-index`). -/
  | baseIndex : OptionKey Nat
  /-- Starting pane index ({lit}`pane-base-index`). -/
  | paneBaseIndex : OptionKey Nat
  /-- Maximum lines kept in pane history ({lit}`history-limit`). -/
  | historyLimit : OptionKey Nat
  /-- Delay in ms after Escape ({lit}`escape-time`). -/
  | escapeTime : OptionKey Nat
  /-- Enable mouse handling ({lit}`mouse`). -/
  | mouse : OptionKey Bool
  /-- Pass focus events through to applications ({lit}`focus-events`). -/
  | focusEvents : OptionKey Bool
  /-- Default {lit}`TERM` value ({lit}`default-terminal`). -/
  | defaultTerminal : OptionKey String
  /-- Keep exited panes open ({lit}`remain-on-exit`). -/
  | remainOnExit : OptionKey RemainOnExit
  /-- Allow programs to rename windows ({lit}`allow-rename`). -/
  | allowRename : OptionKey Bool
  /-- Automatically rename windows after running command ({lit}`automatic-rename`). -/
  | automaticRename : OptionKey Bool
  /-- Mirror input to all panes in window ({lit}`synchronize-panes`). -/
  | synchronizePanes : OptionKey Bool
  /-- Enable or size the status line ({lit}`status`). -/
  | status : OptionKey StatusMode
  /-- Status bar position ({lit}`status-position`). -/
  | statusPosition : OptionKey StatusPosition
  /-- Key bindings used in copy mode ({lit}`mode-keys`). -/
  | modeKeys : OptionKey ModeKeys
  /-- Renumber windows on close ({lit}`renumber-windows`). -/
  | renumberWindows : OptionKey Bool
  /-- Non-active pane border style ({lit}`pane-border-style`). -/
  | paneBorderStyle : OptionKey String
  /-- Active pane border style ({lit}`pane-active-border-style`). -/
  | paneActiveBorderStyle : OptionKey String
  /-- Custom validated option name, including {lit}`@user` options. -/
  | custom (name : OptionName) : OptionKey String

/-- Native option token passed to {lit}`set-option` and {lit}`show-options`. -/
def OptionKey.token {α : Type} : OptionKey α → String
  | .baseIndex => "base-index"
  | .paneBaseIndex => "pane-base-index"
  | .historyLimit => "history-limit"
  | .escapeTime => "escape-time"
  | .mouse => "mouse"
  | .focusEvents => "focus-events"
  | .defaultTerminal => "default-terminal"
  | .remainOnExit => "remain-on-exit"
  | .allowRename => "allow-rename"
  | .automaticRename => "automatic-rename"
  | .synchronizePanes => "synchronize-panes"
  | .status => "status"
  | .statusPosition => "status-position"
  | .modeKeys => "mode-keys"
  | .renumberWindows => "renumber-windows"
  | .paneBorderStyle => "pane-border-style"
  | .paneActiveBorderStyle => "pane-active-border-style"
  | .custom n => n.value

/-- Encode a typed option value to tmux's native string representation. -/
def OptionKey.encode {α : Type} (key : OptionKey α) (value : α) : String :=
  match key, value with
  | .baseIndex, n | .paneBaseIndex, n | .historyLimit, n | .escapeTime, n => toString n
  | .mouse, b | .focusEvents, b | .allowRename, b | .automaticRename, b
  | .synchronizePanes, b | .renumberWindows, b => if b then "on" else "off"
  | .defaultTerminal, s | .paneBorderStyle, s | .paneActiveBorderStyle, s
  | .custom _, s => s
  | .remainOnExit, .off => "off"
  | .remainOnExit, .on => "on"
  | .remainOnExit, .failed => "failed"
  | .remainOnExit, .key => "key"
  | .remainOnExit, .failedKey => "failed-key"
  | .status, .off => "off"
  | .status, .on => "on"
  | .status, .two => "2"
  | .status, .three => "3"
  | .status, .four => "4"
  | .status, .five => "5"
  | .statusPosition, .top => "top"
  | .statusPosition, .bottom => "bottom"
  | .modeKeys, .emacs => "emacs"
  | .modeKeys, .vi => "vi"

/-- Decode a printed tmux option value according to its typed {name}`OptionKey`. -/
def OptionKey.decode {α : Type} (key : OptionKey α) (raw : String) : Except Error α :=
  let bad (expected : String) : Error := .decode ⟨key.token, 0, expected, 0⟩
  match key with
  | .baseIndex | .paneBaseIndex | .historyLimit | .escapeTime =>
    match decimal? raw with
    | some n => .ok n
    | none => .error (bad "unsigned integer")
  | .mouse | .focusEvents | .allowRename | .automaticRename
  | .synchronizePanes | .renumberWindows =>
    match raw with
    | "on" => .ok true
    | "off" => .ok false
    | _ => .error (bad "on or off")
  | .defaultTerminal | .paneBorderStyle | .paneActiveBorderStyle | .custom _ => .ok raw
  | .remainOnExit =>
    match raw with
    | "off" => .ok .off
    | "on" => .ok .on
    | "failed" => .ok .failed
    | "key" => .ok .key
    | "failed-key" => .ok .failedKey
    | _ => .error (bad "off, on, failed, key or failed-key")
  | .status =>
    match raw with
    | "off" => .ok .off
    | "on" => .ok .on
    | "2" => .ok .two
    | "3" => .ok .three
    | "4" => .ok .four
    | "5" => .ok .five
    | _ => .error (bad "off, on or 2..5")
  | .statusPosition =>
    match raw with
    | "top" => .ok .top
    | "bottom" => .ok .bottom
    | _ => .error (bad "top or bottom")
  | .modeKeys =>
    match raw with
    | "emacs" => .ok .emacs
    | "vi" => .ok .vi
    | _ => .error (bad "emacs or vi")

/-- Construct a typed {name}`OptionKey` from a static option name literal. -/
def OptionKey.named (s : String) (_valid : OptionName.valid s = true := by decide) :
    OptionKey String :=
  .custom ⟨s⟩

/-- Construct a typed user option ({lit}`@name`) after ensuring a valid non-empty suffix. -/
def OptionKey.user (suffix : String)
    (_valid : OptionName.validBody suffix.toList = true := by decide) : OptionKey String :=
  .custom ⟨"@" ++ suffix⟩

/-- Validate a custom or user option name at runtime. -/
def OptionKey.checked (s : String) : Except Error (OptionKey String) :=
  OptionName.checked s |>.map .custom

/-- Update mode for the hook's sparse array. -/
inductive HookUpdate where
  /-- Replace the array. -/
  | replace
  /-- Let tmux choose the next unused index. -/
  | append
  /-- Set exactly this index without disturbing the others. -/
  | slot (index : Nat)
deriving DecidableEq, Repr

/-- One observed hook command at its actual index. -/
structure HookEntry where
  /-- Native array index. -/
  index : Nat
  /-- Program as printed by tmux, which may canonicalize quotes. -/
  program : String
deriving DecidableEq, Repr

/-- Resolve a scoped reference before spelling a native target argument. -/
private def targetScope (c : Connection) {k : Kind} (r : Ref k) (mode : Array String) :
    TmuxIO (Array String × Option String) := do
  checkRef c r
  return (mode ++ #["-t", r.id.render], some r.id.render)

/-- Keep global and local flags distinct and return the target used in command diagnostics. -/
private def location (c : Connection) : OptionScope → TmuxIO (Array String × Option String)
  | .server => pure (#["-s"], none)
  | .globalSession => pure (#["-g"], none)
  | .globalWindow => pure (#["-gw"], none)
  | .session r => targetScope c r #[]
  | .window r => targetScope c r #["-w"]
  | .pane r => targetScope c r #["-p"]

/-- Restrict hook queries to their supported scopes. -/
private def hookLocation (c : Connection) : HookScope → TmuxIO (Array String × Option String)
  | .global => pure (#["-g"], none)
  | .session r => targetScope c r #[]

/-- Render a complete hook array name or one explicit sparse index. -/
private def hookName (hook : Hook) (index : Option Nat) : String :=
  match index with
  | some n => s!"{hook.token}[{n}]"
  | none => hook.token

/-- Recognize empty overrides and preserve the server's indices when decoding hook output. -/
private def parseHooks (hook : Hook) (bytes : ByteArray) :
    Except Error (Option (Array HookEntry)) := do
  if bytes.isEmpty then return none
  let result ← text "show-hooks" (← printed bytes)
  if result == hook.token then return some #[]
  let mut entries := #[]
  let intro := hook.token ++ "["
  for line in result.splitOn "\n" do
    unless line.startsWith intro do throw (.protocol "wrong hook on output")
    let rest := (line.drop intro.length).toString
    let digits := (rest.takeWhile Char.isDigit).toString
    let some index := decimal? digits | throw (.protocol "invalid hook index")
    let suffix := (rest.drop digits.length).toString
    unless suffix.startsWith "] " do throw (.protocol "missing hook program")
    entries := entries.push (HookEntry.mk index (suffix.drop 2).toString)
  return some entries

namespace Connection

/-- Set one typed option without requesting FORMAT expansion. Set {lit}`append` to use native
append semantics, including an inherited value where tmux provides one. -/
def setOption {α : Type} (c : Connection) (scope : OptionScope) (key : OptionKey α) (value : α)
    (append := false) (request : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget request
  let (flags, id) ← location c scope
  let mode := if append then #["-a"] else #[]
  let _ ← execute c b
    #[#["set-option"] ++ flags ++ mode ++ #["--", key.token, key.encode value]] true id

/-- Remove the exact local value and restore inheritance. -/
def unsetOption {α : Type} (c : Connection) (scope : OptionScope) (key : OptionKey α)
    (request : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget request
  let (flags, id) ← location c scope
  let _ ← execute c b #[#["set-option", "-u"] ++ flags ++ #["--", key.token]] true id

/--
Read a typed option. With inheritance disabled, {name}`Option.none` means the
scope has no local value. An empty override on a string option produces {lean}`some ""` instead.
Use {name}`Connection.unsetOption` to restore inheritance.
-/
def getOption {α : Type} (c : Connection) (scope : OptionScope) (key : OptionKey α)
    (inheritValue := false) (request : RequestOptions := {}) : TmuxIO (Option α) := do
  let b ← budget request
  let (flags, id) ← location c scope
  let includeParent := if inheritValue then #["-A"] else #[]
  let target := (id.map (fun t => #["-t", t])).getD #[]
  let names := #["after-show-options", "after-display-message"]
  let mut items := #[]
  for event in names do
    items := items.push #["show-hooks", "-g", event]
    items := items.push (#["show-hooks"] ++ target ++ #[event])
  items := items.push (#["display-message", "-p"] ++ target ++ #["option-value"])
  items := items.push (#["show-options", "-qv"] ++ flags ++ includeParent ++ #["--", key.token])
  let answer ← execute c b items false id
  let isolated ← TmuxIO.ofExcept (afterHooks answer names)
  let value ← TmuxIO.ofExcept (afterHeader isolated "option-value\n")
  if value.isEmpty then return none
  let raw ← TmuxIO.ofExcept (text key.token (← TmuxIO.ofExcept (printed value)))
  return some (← TmuxIO.ofExcept (key.decode raw))

/-- Set an explicit tmux command program for an event. tmux parses the program on the server.
Only supply trusted command text. -/
def setHook (c : Connection) (scope : HookScope) (hook : Hook) (program : String)
    (mode : HookUpdate := .replace) (request : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget request
  let (flags, id) ← hookLocation c scope
  let args := if mode == .append then #["-a"] else #[]
  let suffix := match mode with | .slot n => some n | _ => none
  let _ ← execute c b #[#["set-hook"] ++ flags ++ args ++
    #["--", hookName hook suffix, program]] true id

/-- Remove one sparse entry or the complete override. -/
def unsetHook (c : Connection) (scope : HookScope) (hook : Hook) (index : Option Nat := none)
    (request : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget request
  let (flags, id) ← hookLocation c scope
  let _ ← execute c b #[#["set-hook", "-u"] ++ flags ++ #["--", hookName hook index]] true id

/-- Read the selected hook array. An absent local override and an empty override differ. -/
def getHooks (c : Connection) (scope : HookScope) (hook : Hook)
    (request : RequestOptions := {}) : TmuxIO (Option (Array HookEntry)) := do
  let b ← budget request
  let (flags, id) ← hookLocation c scope
  let bytes ← execute c b #[#["show-hooks"] ++ flags ++ #["--", hook.token]] false id
  TmuxIO.ofExcept (parseHooks hook bytes)

/-- Trigger the effective hook for a particular session, including native inheritance. -/
def invokeHook (c : Connection) (session : SessionRef) (hook : Hook)
    (request : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget request
  checkRef c session
  let id := session.id.render
  let _ ← execute c b #[#["set-hook", "-R", "-t", id, "--", hook.token]] true (some id)

end Connection
end Tmux
