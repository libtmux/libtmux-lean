module

public import Tmux.Model

/-! Typed arguments and the native argv boundary. -/

public section
namespace Tmux

/-- What to start in a new pane. An executable receives an actual argument vector. -/
inductive Program where
  /-- Use the server's default program. -/
  | default
  /-- Ask tmux to evaluate an explicit shell command. -/
  | shell (source : String)
  /-- Start a program directly. tmux requires at least one additional argument. -/
  | program (executable : String) (args : Array String) (nonempty : 0 < args.size := by decide)
deriving Repr

/-- Validate a dynamically constructed program argument vector. -/
def Program.checked (executable : String) (args : Array String) : Except Error Program :=
  if h : !executable.isEmpty && 0 < args.size then
    .ok (.program executable args (by simp_all))
  else
    .error (.invalid "direct execution needs a program and at least one argument")

/-- Convert pane startup settings into separate tmux words. -/
def Program.words : Program → Except Error (Array String)
  | .default => .ok #[]
  | .shell s =>
    if s.isEmpty then .error (.invalid "empty shell command") else .ok #[s]
  | .program exe args _ =>
    if exe.isEmpty || args.isEmpty then
      .error (.invalid "direct execution needs a program and at least one argument")
    else .ok (#[exe] ++ args)

/-- Settings for a detached session with explicit terminal dimensions. -/
structure SessionOptions where
  /-- A server-local name. A hash is literal, including in {lit}`#S`. -/
  name : String
  /-- Initial columns. -/
  width : Nat := 80
  /-- Initial rows. -/
  height : Nat := 24
  /-- Startup command for the initial pane. -/
  command : Program := .default
  /-- Environment variables added to the initial session environment via {lit}`-e KEY=VALUE`. -/
  env : Array (String × String) := #[]
  /-- Optional starting working directory ({lit}`-c`). -/
  directory : Option System.FilePath := none
deriving Repr

/-- Encode {lit}`-c` working directory flag after validating non-empty, NUL-free path text. -/
private def dirFlags (dir : Option System.FilePath) : Except Error (Array String) := do
  let some path := dir | return #[]
  let s := path.toString
  if s.isEmpty || s.contains '\x00' then throw (.invalid "invalid working directory")
  return #["-c", s]

/-- Encode {lit}`KEY=VALUE` environment flags after validating keys and NUL boundaries. -/
private def envFlags (vars : Array (String × String)) : Except Error (Array String) := do
  let mut out := #[]
  for (k, v) in vars do
    if k.isEmpty || k.contains '=' || k.contains '\x00' || v.contains '\x00' then
      throw (.invalid "invalid environment variable entry")
    out := out ++ #["-e", s!"{k}={v}"]
  return out

/-- Arguments for a single native request with a successful result decoder. -/
structure Command (α : Type) where
  /-- Couples the result decoder and effect flag to the arguments supplied by each builder. -/
  private mk ::
  /-- One command, without a tmux binary or endpoint flags. -/
  words : Array String
  /-- Whether losing the response leaves a possible side effect. -/
  effect : Bool
  /-- Read a successful reply. -/
  decode : ByteArray → Except Error α

/-- Protect data in arguments where tmux performs one FORMAT expansion.
Other arguments, including the name supplied to break-pane, already take plain text. -/
def Internal.literalFormat (text : String) : String :=
  text.replace "#" "##"

namespace Command

/-- Change only the successful result decoder. -/
def map (f : α → β) (cmd : Command α) : Command β :=
  ⟨cmd.words, cmd.effect, fun bytes => (cmd.decode bytes).map f⟩

/-- Protect a trailing separator in one argv word, independently of shell quoting. -/
@[expose] def escape (s : String) : String :=
  if s.endsWith ";" then (s.dropEnd 1).toString ++ "\\;" else s

/-- Encode one command as arguments to tmux. Reject values that cannot cross exec. -/
@[expose] def argv (words : Array String) : Except Error (Array String) :=
  if words.isEmpty || words.any (·.contains '\x00') then
    .error (.invalid "empty command or NUL argument")
  else .ok (words.map escape)

/-- Require printable text in title context. Escape the separate FORMAT expansion. -/
def title (s : String) : Except Error String :=
  if s.toList.any (fun c => c.toNat < 32 || c.toNat == 127) then
    .error (.invalid "control character in a pane title")
  else .ok (Internal.literalFormat s)

/-- Unbound IDs returned by {lit}`new-session -P`. -/
structure CreatedSessionIds where
  /-- Newly created session ID. -/
  session : SessionId
  /-- Initial window ID inside the new session. -/
  window : WindowId
  /-- Initial pane ID inside the new session's window. -/
  pane : PaneId
deriving Repr, DecidableEq

/-- Unbound IDs returned by {lit}`new-window -P`. -/
structure CreatedWindowIds where
  /-- Newly created window ID. -/
  window : WindowId
  /-- Initial pane ID inside the new window. -/
  pane : PaneId
deriving Repr, DecidableEq

/-- Check the exact single-line ID returned by a creation command. -/
def created (k : Kind) (bytes : ByteArray) : Except Error (Id k) := do
  let fail := Error.decode ⟨"created ID", 0, "one target followed by LF", 0⟩
  let some s := String.fromUTF8? bytes | throw fail
  unless s.endsWith "\n" do throw fail
  let some id := Id.parse? k (s.dropEnd 1).toString | throw fail
  return id

/-- Decode {lit}`$S:@W:%P` plus LF returned by {lit}`new-session -P`. -/
def createdSessionIds (bytes : ByteArray) : Except Error CreatedSessionIds := do
  let fail := Error.decode ⟨"created session IDs", 0, "$S:@W:%P followed by LF", 0⟩
  let some s := String.fromUTF8? bytes | throw fail
  unless s.endsWith "\n" do throw fail
  let [ss, ws, ps] := (s.dropEnd 1).toString.splitOn ":" | throw fail
  let some sid := Id.parse? .session ss | throw fail
  let some wid := Id.parse? .window ws | throw fail
  let some pid := Id.parse? .pane ps | throw fail
  return ⟨sid, wid, pid⟩

/-- Decode {lit}`@W:%P` plus LF returned by {lit}`new-window -P`. -/
def createdWindowIds (bytes : ByteArray) : Except Error CreatedWindowIds := do
  let fail := Error.decode ⟨"created window IDs", 0, "@W:%P followed by LF", 0⟩
  let some s := String.fromUTF8? bytes | throw fail
  unless s.endsWith "\n" do throw fail
  let [ws, ps] := (s.dropEnd 1).toString.splitOn ":" | throw fail
  let some wid := Id.parse? .window ws | throw fail
  let some pid := Id.parse? .pane ps | throw fail
  return ⟨wid, pid⟩

/-- Build a detached session request and return session, window and pane IDs in one call. -/
def newSession (opts : SessionOptions) : Except Error (Command CreatedSessionIds) := do
  if opts.name.isEmpty || opts.width == 0 || opts.height == 0 then
    throw (.invalid "session requires a name and positive dimensions")
  let envs ← envFlags opts.env
  let cwd ← dirFlags opts.directory
  let cmd := #["new-session", "-d", "-P", "-F", "#{session_id}:#{window_id}:#{pane_id}",
    "-s", Internal.literalFormat opts.name, "-x", toString opts.width,
    "-y", toString opts.height] ++ cwd ++ envs ++ #["--"] ++ (← opts.command.words)
  return ⟨cmd, true, createdSessionIds⟩

/-- Change the title of an explicitly named pane. -/
def setPaneTitle (id : PaneId) (text : String) : Except Error (Command Unit) := do
  return ⟨#["select-pane", "-t", id.render, "-T", ← title text], true, fun _ => .ok ()⟩

end Command

/-- A split that leaves a positive share for both sides. -/
structure Percent where
  /-- Whole percentage. -/
  value : Nat
  /-- Statically verified bounds. -/
  valid : 0 < value ∧ value < 100
deriving Repr, DecidableEq

/-- A statically known percentage. -/
def Percent.ofNat (n : Nat) (h : 0 < n ∧ n < 100 := by decide) : Percent := ⟨n, h⟩

/-- Validate a percentage read at runtime. -/
def Percent.checked (n : Nat) : Except Error Percent :=
  if h : 0 < n ∧ n < 100 then .ok ⟨n, h⟩ else .error (.invalid "percentage must be 1 through 99")

/-- A positive number of terminal cells. The daemon still determines whether they fit. -/
structure Cells where
  /-- Requested extent. -/
  value : Nat
  /-- A positive dimension. -/
  positive : 0 < value
deriving Repr, DecidableEq

/-- A statically known positive cell count. -/
def Cells.ofNat (n : Nat) (h : 0 < n := by decide) : Cells := ⟨n, h⟩

/-- Validate a cell count read at runtime. -/
def Cells.checked (n : Nat) : Except Error Cells :=
  if h : 0 < n then .ok ⟨n, h⟩ else .error (.invalid "expected positive cell count")

/-- Size of a new pane. -/
inductive SplitSize where
  /-- Use the native default. -/
  | automatic
  /-- Allocate a percentage of the parent. -/
  | percent (share : Percent)
  /-- Request a positive count of rows or columns. -/
  | cells (extent : Cells)
deriving Repr

/-- Where the new or moved pane should appear relative to its target. -/
inductive Placement where
  /-- Split horizontally with the new pane on the left. -/
  | left
  /-- Split horizontally with the new pane on the right. -/
  | right
  /-- Place the new pane above the target. -/
  | above
  /-- Place the new pane below the target. -/
  | below
deriving Repr

/-- Native orientation and before flags for pane movement. -/
def Placement.flags : Placement → Array String
  | .left => #["-h", "-b"]
  | .right => #["-h"]
  | .above => #["-v", "-b"]
  | .below => #["-v"]

/-- Settings for a new pane with a directly returned ID. -/
structure SplitOptions where
  /-- Relative placement. -/
  placement : Placement := .below
  /-- Native size argument. -/
  size : SplitSize := .automatic
  /-- Whether to select the new pane. -/
  select : Bool := false
  /-- Startup program. -/
  command : Program := .default
  /-- Environment variables added to the pane environment via {lit}`-e KEY=VALUE`. -/
  env : Array (String × String) := #[]
  /-- Optional starting working directory ({lit}`-c`). -/
  directory : Option System.FilePath := none
deriving Repr

/-- Direction to grow or adjust a pane boundary. -/
inductive ResizeDirection where
  /-- Resize upward ({lit}`-U`). -/
  | up
  /-- Resize downward ({lit}`-D`). -/
  | down
  /-- Resize leftward ({lit}`-L`). -/
  | left
  /-- Resize rightward ({lit}`-R`). -/
  | right
deriving Repr, DecidableEq

/-- Native flag for a pane resize direction. -/
def ResizeDirection.flag : ResizeDirection → String
  | .up => "-U"
  | .down => "-D"
  | .left => "-L"
  | .right => "-R"

/-- Settings for restarting a pane or window command via respawn. -/
structure RespawnOptions where
  /-- Kill any active process in the target before restarting ({lit}`-k`). -/
  killExisting : Bool := true
  /-- Optional starting working directory ({lit}`-c`). -/
  directory : Option System.FilePath := none
  /-- Environment variables set for the restarted command ({lit}`-e KEY=VALUE`). -/
  env : Array (String × String) := #[]
  /-- Replacement command, or {name}`Program.default` to reuse the configured command. -/
  command : Program := .default
deriving Repr

/-- Settings for displaying a popup window via {lit}`display-popup`. -/
structure PopupOptions where
  /-- Target tty client name ({lit}`-c`). Required over control mode unless closing an existing
  popup ({lit}`-C`). -/
  client : Option String := none
  /-- Close an existing popup on the target client instead of opening one ({lit}`-C`). -/
  closeExisting : Bool := false
  /-- Optional popup title ({lit}`-T`). -/
  title : Option String := none
  /-- Optional starting working directory ({lit}`-d`). -/
  directory : Option System.FilePath := none
  /-- Optional width in cells ({lit}`-w`). -/
  width : Option Cells := none
  /-- Optional height in cells ({lit}`-h`). -/
  height : Option Cells := none
  /-- Optional horizontal position ({lit}`-x`). -/
  x : Option Nat := none
  /-- Optional vertical position ({lit}`-y`). -/
  y : Option Nat := none
  /-- Close the popup automatically when its command exits ({lit}`-E`). -/
  closeOnExit : Bool := true
  /-- Omit the popup border ({lit}`-B`). -/
  borderless : Bool := false
  /-- Environment variables passed to the popup command ({lit}`-e KEY=VALUE`). -/
  env : Array (String × String) := #[]
  /-- Program executed inside the popup. -/
  command : Program := .default
deriving Repr

namespace Command

/-- Build a floating pane and request its native ID directly. A modal pane takes focus. -/
def floating (parent : PaneId) (modal : Bool) (program : Program) :
    Except Error (Command PaneId) := do
  let args := #["new-pane", if modal then "-O" else "-d", "-P", "-F", "#{pane_id}",
    "-t", parent.render, "--"]
  return ⟨args ++ (← program.words), true, created .pane⟩

end Command

/-- Settings for a new window. -/
structure WindowOptions where
  /-- Optional window name. Hashes stay literal. Omit for native naming. -/
  name : Option String := none
  /-- Omit to let tmux assign the next free slot. -/
  index : Option Nat := none
  /-- Whether to select the new window. -/
  select : Bool := false
  /-- Initial program. -/
  command : Program := .default
  /-- Environment variables added to the window pane via {lit}`-e KEY=VALUE`. -/
  env : Array (String × String) := #[]
  /-- Optional starting working directory ({lit}`-c`). -/
  directory : Option System.FilePath := none
deriving Repr

/-- Validated arbitrary tmux key token such as a modified chord or keypad name. -/
structure KeyToken where
  /-- Enforces non-empty text free of whitespace and ASCII control characters. -/
  private mk ::
  /-- Native tmux key name. -/
  value : String
deriving Repr, DecidableEq

/-- Explicit key events, including navigation, function keys and validated custom chords. -/
inductive Key where
  /-- Return. -/
  | enter
  /-- Horizontal tab. -/
  | tab
  /-- Escape. -/
  | escape
  /-- Backspace. -/
  | backspace
  /-- Control-C. -/
  | ctrlC
  /-- Control-D. -/
  | ctrlD
  /-- Left arrow. -/
  | left
  /-- Right arrow. -/
  | right
  /-- Up arrow. -/
  | up
  /-- Down arrow. -/
  | down
  /-- Space bar. -/
  | space
  /-- Reverse tab ({lit}`BTab`). -/
  | backTab
  /-- Insert key. -/
  | insert
  /-- Delete key. -/
  | delete
  /-- Home key. -/
  | home
  /-- End key. -/
  | end
  /-- Page up key. -/
  | pageUp
  /-- Page down key. -/
  | pageDown
  /-- Function key F1. -/
  | f1
  /-- Function key F2. -/
  | f2
  /-- Function key F3. -/
  | f3
  /-- Function key F4. -/
  | f4
  /-- Function key F5. -/
  | f5
  /-- Function key F6. -/
  | f6
  /-- Function key F7. -/
  | f7
  /-- Function key F8. -/
  | f8
  /-- Function key F9. -/
  | f9
  /-- Function key F10. -/
  | f10
  /-- Function key F11. -/
  | f11
  /-- Function key F12. -/
  | f12
  /-- Any validated tmux key name or modifier chord ({lit}`Key.named` or {lit}`Key.checked`). -/
  | custom (token : KeyToken)
deriving Repr, DecidableEq

/-- Check whether text is a single non-empty native tmux key token without spaces or controls. -/
@[expose] def Key.validToken (s : String) : Bool :=
  match s.toList with
  | [] => false
  | cs => cs.all fun c =>
    let n := c.toNat
    33 ≤ n && n != 127 && n != 160

/-- Build a validated {name}`Key` from a static key token literal. -/
def Key.named (s : String) (_valid : Key.validToken s = true := by decide) : Key :=
  .custom ⟨s⟩

/-- Validate a key token constructed at runtime. -/
def Key.checked (s : String) : Except Error Key :=
  if validToken s then .ok (.custom ⟨s⟩) else .error (.invalid "invalid tmux key token")

/-- Serialize a key as one canonical name. -/
def Key.token : Key → String
  | .enter => "Enter"
  | .tab => "Tab"
  | .escape => "Escape"
  | .backspace => "BSpace"
  | .ctrlC => "C-c"
  | .ctrlD => "C-d"
  | .left => "Left"
  | .right => "Right"
  | .up => "Up"
  | .down => "Down"
  | .space => "Space"
  | .backTab => "BTab"
  | .insert => "Insert"
  | .delete => "Delete"
  | .home => "Home"
  | .end => "End"
  | .pageUp => "PageUp"
  | .pageDown => "PageDown"
  | .f1 => "F1"
  | .f2 => "F2"
  | .f3 => "F3"
  | .f4 => "F4"
  | .f5 => "F5"
  | .f6 => "F6"
  | .f7 => "F7"
  | .f8 => "F8"
  | .f9 => "F9"
  | .f10 => "F10"
  | .f11 => "F11"
  | .f12 => "F12"
  | .custom k => k.value

/-- Add tmux modifier prefix unless already present on the token. -/
private def addKeyPrefix (tag : String) (k : Key) : Except Error Key := do
  let raw := k.token
  if raw.startsWith tag then throw (.invalid s!"duplicate {tag} modifier on key")
  Key.checked (tag ++ raw)

/-- Apply the Control modifier ({lit}`C-`) to a key, rejecting duplicate {lit}`C-` prefixes. -/
def Key.withCtrl (k : Key) : Except Error Key := addKeyPrefix "C-" k

/-- Apply the Meta/Alt modifier ({lit}`M-`) to a key, rejecting duplicate {lit}`M-` prefixes. -/
def Key.withAlt (k : Key) : Except Error Key := addKeyPrefix "M-" k

/-- Apply the Shift modifier ({lit}`S-`) to a key, rejecting duplicate {lit}`S-` prefixes. -/
def Key.withShift (k : Key) : Except Error Key := addKeyPrefix "S-" k

namespace Command

/-- Build a split using {lit}`-l N%` even where the older percent flag is broken. -/
def splitPane (pane : PaneId) (opts : SplitOptions) : Except Error (Command PaneId) := do
  let dims := match opts.size with
    | .automatic => #[]
    | .percent p => #["-l", s!"{p.value}%"]
    | .cells c => #["-l", toString c.value]
  let select := if opts.select then #[] else #["-d"]
  let cwd ← dirFlags opts.directory
  let envs ← envFlags opts.env
  let args := #["split-window", "-t", pane.render, "-P", "-F", "#{pane_id}"] ++
    select ++ opts.placement.flags ++ dims ++ cwd ++ envs ++ #["--"] ++ (← opts.command.words)
  return ⟨args, true, created .pane⟩

/-- Start a window in a specific session and return both window and pane IDs in one call. -/
def newWindow (session : SessionId) (opts : WindowOptions) :
    Except Error (Command CreatedWindowIds) := do
  let target := session.render ++ ":" ++ (opts.index.map toString).getD ""
  let select := if opts.select then #[] else #["-d"]
  let name := (opts.name.map (fun t => #["-n", Internal.literalFormat t])).getD #[]
  let cwd ← dirFlags opts.directory
  let envs ← envFlags opts.env
  let args := #["new-window", "-t", target, "-P", "-F", "#{window_id}:#{pane_id}"] ++
    select ++ name ++ cwd ++ envs ++ #["--"] ++ (← opts.command.words)
  return ⟨args, true, createdWindowIds⟩

/-- Move a pane into its own window and request the new window's ID. -/
def breakPane (pane : PaneId) (name : Option String) : Command WindowId :=
  let args := #["break-pane", "-d", "-s", pane.render, "-P", "-F", "#{window_id}"] ++
    (name.map (fun s => #["-n", s])).getD #[]
  ⟨args, true, created .window⟩

/-- Send text as one literal argument without an implicit Return. -/
def sendText (pane : PaneId) (text : String) : Command Unit :=
  ⟨#["send-keys", "-t", pane.render, "-l", "--", text], true, fun _ => .ok ()⟩

/-- Interpret only explicit key tokens. -/
def sendKeys (pane : PaneId) (keys : Array Key) : Except Error (Command Unit) := do
  if keys.isEmpty then throw (.invalid "expected at least one key")
  return ⟨#["send-keys", "-t", pane.render, "--"] ++ keys.map Key.token, true, fun _ => .ok ()⟩

/-- Resize one pane along a direction by a positive cell count. -/
def resizePane (pane : PaneId) (dir : ResizeDirection) (amount : Cells) : Command Unit :=
  ⟨#["resize-pane", "-t", pane.render, dir.flag, toString amount.value], true, fun _ => .ok ()⟩

/-- Assemble common respawn flags and command words for a pane or window target. -/
def respawnWords (verb target : String) (opts : RespawnOptions) :
    Except Error (Array String) := do
  let mut args := #[verb, "-t", target]
  if opts.killExisting then args := args.push "-k"
  args := args ++ (← dirFlags opts.directory)
  args := args ++ (← envFlags opts.env)
  let cmd ← opts.command.words
  if cmd.isEmpty then return args
  return args ++ #["--"] ++ cmd

/-- Restart one pane's command with optional replacement program and environment. -/
def respawnPane (pane : PaneId) (opts : RespawnOptions := {}) : Except Error (Command Unit) := do
  return ⟨← respawnWords "respawn-pane" pane.render opts, true, fun _ => .ok ()⟩

/-- Clear a pane's scrollback history buffer. -/
def clearHistory (pane : PaneId) : Command Unit :=
  ⟨#["clear-history", "-t", pane.render], true, fun _ => .ok ()⟩

/-- Build a no-output targeted command whose successful reply carries no body. -/
def targeted (verb : String) (id : Id k) (args : Array String := #[]) : Command Unit :=
  ⟨#[verb, "-t", id.render] ++ args, true, fun _ => .ok ()⟩

/-- Destroy a session and any windows with no other placements. -/
def killSession (session : SessionId) : Command Unit :=
  targeted "kill-session" session

/-- Rename a session by identity while keeping hashes literal. -/
def renameSession (session : SessionId) (name : String) : Command Unit :=
  targeted "rename-session" session #["--", Internal.literalFormat name]

/-- Destroy a physical window and all of its session placements. -/
def killWindow (window : WindowId) : Command Unit :=
  targeted "kill-window" window

/-- Rename a physical window in all placements while keeping hashes literal. -/
def renameWindow (window : WindowId) (name : String) : Command Unit :=
  targeted "rename-window" window #["--", Internal.literalFormat name]

/-- Select a physical window in its active session context. -/
def selectWindow (window : WindowId) : Command Unit :=
  targeted "select-window" window

/-- Destroy one pane, including every linked appearance of its window. -/
def killPane (pane : PaneId) : Command Unit :=
  targeted "kill-pane" pane

/-- Select one pane within its window. -/
def selectPane (pane : PaneId) : Command Unit :=
  targeted "select-pane" pane

/-- Swap two distinct panes, keeping focus on the current pane unless {lit}`follow` is set. -/
def swapPane (source destination : PaneId) (follow := false) : Except Error (Command Unit) := do
  if source == destination then throw (.invalid "cannot swap a pane with itself")
  let keep := if follow then #[] else #["-d"]
  return ⟨#["swap-pane"] ++ keep ++ #["-s", source.render, "-t", destination.render],
    true, fun _ => .ok ()⟩

/-- Attach or replace a shell output pipe on one pane, or stop piping with {name}`Option.none`. -/
def pipePane (pane : PaneId) (shellCommand : Option String) (onlyIfClosed := false) :
    Except Error (Command Unit) := do
  let mut args := #["pipe-pane", "-t", pane.render]
  if onlyIfClosed then args := args.push "-o"
  if let some cmd := shellCommand then
    if cmd.isEmpty || cmd.contains '\x00' then throw (.invalid "invalid pipe shell command")
    args := args ++ #["--", cmd]
  return ⟨args, true, fun _ => .ok ()⟩

/-- Reject empty values and ASCII control characters in popup labels or client names. -/
private def hasCtrlChar (s : String) : Bool :=
  s.toUTF8.data.any fun b => b.toNat < 32 || b.toNat == 127

/-- Build a {lit}`display-popup` command with optional client/pane target and geometry. -/
def displayPopup (target : Option PaneId) (opts : PopupOptions) :
    Except Error (Command Unit) := do
  let mut args := #["display-popup"]
  if let some id := target then args := args ++ #["-t", id.render]
  if let some client := opts.client then
    if client.isEmpty || hasCtrlChar client then throw (.invalid "invalid popup client")
    args := args ++ #["-c", client]
  if opts.closeExisting then
    return ⟨args.push "-C", true, fun _ => .ok ()⟩
  if opts.closeOnExit then args := args.push "-E"
  if opts.borderless then args := args.push "-B"
  if let some t := opts.title then
    if hasCtrlChar t then throw (.invalid "invalid popup title")
    args := args ++ #["-T", Internal.literalFormat t]
  if let some dir := opts.directory then
    let s := dir.toString
    if s.isEmpty || s.contains '\x00' then throw (.invalid "invalid working directory")
    args := args ++ #["-d", s]
  if let some w := opts.width then args := args ++ #["-w", toString w.value]
  if let some h := opts.height then args := args ++ #["-h", toString h.value]
  if let some x := opts.x then args := args ++ #["-x", toString x]
  if let some y := opts.y then args := args ++ #["-y", toString y]
  args := args ++ (← envFlags opts.env)
  let cmd ← opts.command.words
  if cmd.isEmpty then return ⟨args, true, fun _ => .ok ()⟩
  return ⟨args ++ #["--"] ++ cmd, true, fun _ => .ok ()⟩

end Command
end Tmux
