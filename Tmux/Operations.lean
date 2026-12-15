module

public import Tmux.Connection

/-! One-shot, targeted tmux operations. A slot is useful only with a window identity witness. -/

public section
namespace Tmux
open Internal

/-- The server's stdout for a literal native command, including any owner hook output. -/
structure NativeOutput where
  /-- Bytes exactly as printed by the client. -/
  stdout : ByteArray

/-- A particular placement of an observed window in one session. -/
structure LinkRef where
  /-- Captures the session and window references together with their observed slot. -/
  private mk ::
  /-- Owning session. -/
  session : SessionRef
  /-- Window expected at this slot. -/
  window : WindowRef
  /-- Observed position, checked again at dispatch. -/
  index : Nat

/-- Native layout names supported across the checked releases. -/
inductive NamedLayout where
  /-- Equal columns. -/
  | evenHorizontal
  /-- Equal rows. -/
  | evenVertical
  /-- Main pane above the others. -/
  | mainHorizontal
  /-- Main pane to the left. -/
  | mainVertical
  /-- Main pane below the others, from 3.5. -/
  | mainHorizontalMirrored
  /-- Main pane to the right, from 3.5. -/
  | mainVerticalMirrored
  /-- Native rectangular tiling. -/
  | tiled
deriving Repr, DecidableEq

/-- Canonical layout token. -/
def NamedLayout.token : NamedLayout → String
  | .evenHorizontal => "even-horizontal"
  | .evenVertical => "even-vertical"
  | .mainHorizontal => "main-horizontal"
  | .mainVertical => "main-vertical"
  | .mainHorizontalMirrored => "main-horizontal-mirrored"
  | .mainVerticalMirrored => "main-vertical-mirrored"
  | .tiled => "tiled"

namespace Connection

/-- Eligibility on this connection's observed generation. Dispatch rechecks identity. -/
def supports (c : Connection) (feature : Capability) := c.daemon.version.supports feature

/-- Submit one reviewed native argv item. Use explicit targets. No shell interprets the
outer arguments. A supplied shell program, FORMAT or hook body is opaque and can have
its own effects. This returns raw client output, including any extra owner messages. -/
def raw (c : Connection) (words : Array String) (options : RequestOptions := {}) :
    TmuxIO NativeOutput := do
  let b ← budget options
  let item ← TmuxIO.ofExcept (Native.prepare c.daemon.version words true)
  return ⟨← execute c b #[item] true⟩

/-- Name a placement from this connection's observation. -/
def linkRef (c : Connection) (s : Snapshot) (link : WindowLink) : TmuxIO LinkRef := do
  let session ← c.sessionRef s link.sessionId
  let window ← c.windowRef s link.windowId
  unless (s.windowLinksIn link.sessionId).toArray.contains link do
    throw (.stale "window link")
  return ⟨session, window, link.index⟩

/--
Require one placement via {name}`Selection.one` and resolve it with {name}`Connection.linkRef`.
-/
def oneLinkRef (c : Connection) (rows : Selection WindowLink) : TmuxIO LinkRef := do
  c.linkRef rows.snapshot (← rows.one)

/--
Check the session, index and window together in tmux's synchronous conditional.
A vacant index can resolve to a window name or prefix, even for the same window
after a move. Checking only the window ID would act on the new placement.
-/
private def changeLink (c : Connection) (b : Budget) (link : LinkRef)
    (destination : Option (SessionRef × Nat)) : TmuxIO Unit := do
  checkRef c link.session
  checkRef c link.window
  let source := s!"{link.session.id}:{link.index}"
  let condition := "#{==:#{session_id}:#{window_index}:#{window_id}," ++
    source ++ ":" ++ link.window.id.render ++ "}"
  -- -F evaluates synchronously. All words in this branch are generated from numeric IDs.
  let change ← match destination with
    | none => pure s!"unlink-window -t '{source}'"
    | some (toSession, slot) => do
      checkRef c toSession
      pure s!"move-window -d -s '{source}' -t '{toSession.id}:{slot}'"
  let answer ← execute c b #[#["if-shell", "-F", "-t", source, condition, change,
    "display-message -p moved-slot"]] true (some source) (destination.map (·.1.id.render))
  if answer == "moved-slot\n".toUTF8 then throw (.stale source)
  unless answer.isEmpty do
    throw (uncertain c "if-shell" (some source) "unexpected output while changing a window link")

/-- Remove this link only if the slot still refers to the observed window.
tmux refuses to unlink a last placement. -/
def unlinkWindow (c : Connection) (link : LinkRef) (options : RequestOptions := {}) :
    TmuxIO Unit := do
  changeLink c (← budget options) link none

/-- Move one checked session slot to an unused destination. If the source has moved,
resolve a new {name}`LinkRef` from a fresh snapshot before moving it again. -/
def moveWindow (c : Connection) (link : LinkRef) (session : SessionRef) (index : Nat)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  changeLink c (← budget options) link (some (session, index))

/-- Create a new window and use the ID returned by the daemon. -/
def newWindow (c : Connection) (session : SessionRef) (opts : WindowOptions := {})
    (options : RequestOptions := {}) : TmuxIO WindowRef := do
  let b ← budget options
  checkRef c session
  let cmd ← TmuxIO.ofExcept (Command.newWindow session.id opts)
  submitRef c b cmd (some session.id.render)

/--
Check the reference and pass its exact target to a command whose successful result carries no data.
-/
private def targetUnit (c : Connection) {k : Kind} (r : Ref k) (verb : String)
    (args : Array String) (options : RequestOptions) : TmuxIO Unit := do
  let b ← budget options
  checkRef c r
  let _ ← execute c b #[#[verb, "-t", r.id.render] ++ args] true (some r.id.render)

/-- Select this pane in its window. An actual selection change can fire the owner's hook. -/
def selectPane (c : Connection) (p : PaneRef) (options : RequestOptions := {}) : TmuxIO Unit :=
  targetUnit c p "select-pane" #[] options

/-- Rename the session by identity. tmux keeps a literal {lit}`#S` in the new name. -/
def renameSession (c : Connection) (s : SessionRef) (name : String)
    (options : RequestOptions := {}) : TmuxIO Unit :=
  targetUnit c s "rename-session" #["--", literalFormat name] options

/-- Rename the physical window in all its placements. Hashes in the name stay literal. -/
def renameWindow (c : Connection) (w : WindowRef) (name : String)
    (options : RequestOptions := {}) : TmuxIO Unit :=
  targetUnit c w "rename-window" #["--", literalFormat name] options

/-- Destroy the session and any windows with no other links. -/
def killSession (c : Connection) (s : SessionRef) (options : RequestOptions := {}) :
    TmuxIO Unit :=
  targetUnit c s "kill-session" #[] options

/-- Destroy the physical window and every placement of it. -/
def killWindow (c : Connection) (w : WindowRef) (options : RequestOptions := {}) :
    TmuxIO Unit :=
  targetUnit c w "kill-window" #[] options

/-- Apply a named layout to a window. Mirrored layouts require 3.5. -/
def selectLayout (c : Connection) (w : WindowRef) (layout : NamedLayout)
    (options : RequestOptions := {}) : TmuxIO Unit :=
  targetUnit c w "select-layout" #[layout.token] options

/-- Split a pane once and return the new target without a second lookup. -/
def splitPane (c : Connection) (pane : PaneRef) (opts : SplitOptions := {})
    (options : RequestOptions := {}) : TmuxIO PaneRef := do
  let b ← budget options
  checkRef c pane
  let cmd ← TmuxIO.ofExcept (Command.splitPane pane.id opts)
  submitRef c b cmd (some pane.id.render)

/-- Move a pane beside another pane. References continue to identify the same panes. -/
def movePane (c : Connection) (pane destination : PaneRef) (whereTo : Placement)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c pane
  checkRef c destination
  if pane.id == destination.id then throw (.invalid "cannot move a pane beside itself")
  let args := #["move-pane", "-d", "-s", pane.id.render, "-t", destination.id.render]
  let _ ← execute c b #[args ++ whereTo.flags] true (some pane.id.render)
    (some destination.id.render)

/-- Move a pane into a new window. Exact 3.7 is refused before moving anything. -/
def breakPane (c : Connection) (pane : PaneRef) (name : Option String := none)
    (options : RequestOptions := {}) : TmuxIO WindowRef := do
  let b ← budget options
  checkRef c pane
  submitRef c b (Command.breakPane pane.id name) (some pane.id.render)

/-- Send literal text, with no implicit Enter or wait for the receiving program. -/
def sendText (c : Connection) (pane : PaneRef) (text : String) (options : RequestOptions := {}) :
    TmuxIO Unit := do
  let b ← budget options
  checkRef c pane
  submit c b (Command.sendText pane.id text) (some pane.id.render)

/-- Send explicit named keys in order. -/
def sendKeys (c : Connection) (pane : PaneRef) (keys : Array Key)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c pane
  submit c b (← TmuxIO.ofExcept (Command.sendKeys pane.id keys)) (some pane.id.render)

/-- Request the server's formatted key names for one table. Requires 3.7. -/
def listKeys (c : Connection) (tableName : String) (options : RequestOptions := {}) :
    TmuxIO (Array String) := do
  let b ← budget options
  let bytes ← execute c b #[#["list-keys", "-T", tableName, "-F", "#{key_string}"]] false
  let some text := String.fromUTF8? bytes | throw (.protocol "invalid key list")
  if text.isEmpty then return #[]
  unless text.endsWith "\n" do throw (.protocol "missing key list terminator")
  let names := (text.dropEnd 1).toString.splitOn "\n"
  if names.any String.isEmpty then throw (.protocol "empty key name")
  return names.toArray

/-- Run explicit shell source and return tmux's line-oriented job output. The native
job interface merges streams and gives no shell exit code or byte fidelity. -/
def runJob (c : Connection) (source : String) (options : RequestOptions := {}) :
    TmuxIO ByteArray := do
  let b ← budget options
  TmuxIO.ofExcept (avoid c.daemon.version .jobOutput)
  execute c b #[#["run-shell", "--", source]] true

end Connection
end Tmux
