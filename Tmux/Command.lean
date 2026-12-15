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
deriving Repr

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

/-- Check the exact single-line ID returned by a creation command. -/
def created (k : Kind) (bytes : ByteArray) : Except Error (Id k) := do
  let fail := Error.decode ⟨"created ID", 0, "one target followed by LF", 0⟩
  let some s := String.fromUTF8? bytes | throw fail
  unless s.endsWith "\n" do throw fail
  let some id := Id.parse? k (s.dropEnd 1).toString | throw fail
  return id

/-- Build a detached session request and request its ID in the same operation. -/
def newSession (opts : SessionOptions) : Except Error (Command SessionId) := do
  if opts.name.isEmpty || opts.width == 0 || opts.height == 0 then
    throw (.invalid "session requires a name and positive dimensions")
  let cmd := #["new-session", "-d", "-P", "-F", "#{session_id}",
    "-s", Internal.literalFormat opts.name, "-x", toString opts.width, "-y", toString opts.height,
    "--"] ++ (← opts.command.words)
  return ⟨cmd, true, created .session⟩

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
deriving Repr

/-- Explicit key events. Text goes through the separate literal path. -/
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
deriving Repr, DecidableEq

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

namespace Command

/-- Build a split using {lit}`-l N%` even where the older percent flag is broken. -/
def splitPane (pane : PaneId) (opts : SplitOptions) : Except Error (Command PaneId) := do
  let dims := match opts.size with
    | .automatic => #[]
    | .percent p => #["-l", s!"{p.value}%"]
    | .cells c => #["-l", toString c.value]
  let select := if opts.select then #[] else #["-d"]
  let args := #["split-window", "-t", pane.render, "-P", "-F", "#{pane_id}"] ++
    select ++ opts.placement.flags ++ dims ++ #["--"] ++ (← opts.command.words)
  return ⟨args, true, created .pane⟩

/-- Start a window in a specific session. Never replace an existing slot. -/
def newWindow (session : SessionId) (opts : WindowOptions) : Except Error (Command WindowId) := do
  let target := session.render ++ ":" ++ (opts.index.map toString).getD ""
  let select := if opts.select then #[] else #["-d"]
  let name := (opts.name.map (fun t => #["-n", Internal.literalFormat t])).getD #[]
  let args := #["new-window", "-t", target, "-P", "-F", "#{window_id}"] ++
    select ++ name ++ #["--"] ++ (← opts.command.words)
  return ⟨args, true, created .window⟩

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

end Command
end Tmux
