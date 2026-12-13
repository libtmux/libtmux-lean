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
  | program (executable : String) (args : Array String)
deriving Repr

/-- Convert pane startup settings into separate tmux words. -/
def Program.words : Program → Except Error (Array String)
  | .default => .ok #[]
  | .shell s =>
    if s.isEmpty then .error (.invalid "empty shell command") else .ok #[s]
  | .program exe args =>
    if exe.isEmpty || args.isEmpty then
      .error (.invalid "direct execution needs a program and at least one argument")
    else .ok (#[exe] ++ args)

/-- Settings for a detached session with explicit terminal dimensions. -/
structure SessionOptions where
  /-- A server-local name. -/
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
  private mk ::
  /-- One command, without a tmux binary or endpoint flags. -/
  words : Array String
  /-- Whether losing the response leaves a possible side effect. -/
  effect : Bool
  /-- Read a successful reply. -/
  decode : ByteArray → Except Error α

namespace Command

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
  else .ok (s.replace "#" "##")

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
  let cmd := #["new-session", "-d", "-P", "-F", "#{session_id}", "-s", opts.name,
    "-x", toString opts.width, "-y", toString opts.height, "--"] ++ (← opts.command.words)
  return ⟨cmd, true, created .session⟩

/-- Change the title of an explicitly named pane. -/
def setPaneTitle (id : PaneId) (text : String) : Except Error (Command Unit) := do
  return ⟨#["select-pane", "-t", id.render, "-T", ← title text], true, fun _ => .ok ()⟩

end Command
end Tmux
