module

public import Tmux.Capture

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
deriving DecidableEq, Repr

/-- Full native event name. -/
def Hook.token : Hook → String
  | .afterSelectPane => "after-select-pane"
  | .afterSplitWindow => "after-split-window"
  | .afterCapturePane => "after-capture-pane"
  | .afterDisplayMessage => "after-display-message"
  | .clientAttached => "client-attached"
  | .clientDetached => "client-detached"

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

/-- Reject an invalid option name before constructing its command. -/
private def validName (name : String) : TmuxIO Unit := do
  if name.isEmpty || name == "@" ||
      !name.toList.all (fun c => c.isAlphanum || "@-_.".contains c) then
    throw (.invalid "expected one native option name")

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

/-- Set one option without requesting FORMAT expansion. Set {lit}`append` to use native append
semantics, including an inherited value where tmux provides one. -/
def setOption (c : Connection) (scope : OptionScope) (name value : String) (append := false)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  validName name
  let (flags, id) ← location c scope
  let mode := if append then #["-a"] else #[]
  let _ ← execute c b #[#["set-option"] ++ flags ++ mode ++ #["--", name, value]] true id

/-- Remove the exact local value and restore inheritance. -/
def unsetOption (c : Connection) (scope : OptionScope) (name : String)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  validName name
  let (flags, id) ← location c scope
  let _ ← execute c b #[#["set-option", "-u"] ++ flags ++ #["--", name]] true id

/--
Read a native printed option. With inheritance disabled, {name}`Option.none` means the
scope has no local value. An empty override produces {lean}`some ""` instead.
Use {name}`Connection.unsetOption` to restore inheritance.
-/
def getOption (c : Connection) (scope : OptionScope) (name : String) (inheritValue := false)
    (options : RequestOptions := {}) : TmuxIO (Option String) := do
  let b ← budget options
  validName name
  let (flags, id) ← location c scope
  let includeParent := if inheritValue then #["-A"] else #[]
  let target := (id.map (fun t => #["-t", t])).getD #[]
  let names := #["after-show-options", "after-display-message"]
  let mut items := #[]
  for event in names do
    items := items.push #["show-hooks", "-g", event]
    items := items.push (#["show-hooks"] ++ target ++ #[event])
  items := items.push (#["display-message", "-p"] ++ target ++ #["option-value"])
  items := items.push (#["show-options", "-qv"] ++ flags ++ includeParent ++ #["--", name])
  let answer ← execute c b items false id
  let isolated ← TmuxIO.ofExcept (afterHooks answer names)
  let value ← TmuxIO.ofExcept (afterHeader isolated "option-value\n")
  if value.isEmpty then return none
  return some (← TmuxIO.ofExcept (text name (← TmuxIO.ofExcept (printed value))))

/-- Set an explicit tmux command program for an event. tmux parses the program on the server.
Only supply trusted command text. -/
def setHook (c : Connection) (scope : HookScope) (hook : Hook) (program : String)
    (mode : HookUpdate := .replace) (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  let (flags, id) ← hookLocation c scope
  let args := if mode == .append then #["-a"] else #[]
  let suffix := match mode with | .slot n => some n | _ => none
  let _ ← execute c b #[#["set-hook"] ++ flags ++ args ++
    #["--", hookName hook suffix, program]] true id

/-- Remove one sparse entry or the complete override. -/
def unsetHook (c : Connection) (scope : HookScope) (hook : Hook) (index : Option Nat := none)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  let (flags, id) ← hookLocation c scope
  let _ ← execute c b #[#["set-hook", "-u"] ++ flags ++ #[hookName hook index]] true id

/-- Read the selected hook array. An absent local override and an empty override differ. -/
def getHooks (c : Connection) (scope : HookScope) (hook : Hook)
    (options : RequestOptions := {}) : TmuxIO (Option (Array HookEntry)) := do
  let b ← budget options
  let (flags, id) ← hookLocation c scope
  let bytes ← execute c b #[#["show-hooks"] ++ flags ++ #[hook.token]] false id
  TmuxIO.ofExcept (parseHooks hook bytes)

/-- Trigger the effective hook for a particular session, including native inheritance. -/
def invokeHook (c : Connection) (session : SessionRef) (hook : Hook)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c session
  let id := session.id.render
  let _ ← execute c b #[#["set-hook", "-R", "-t", id, hook.token]] true (some id)

end Connection
end Tmux
