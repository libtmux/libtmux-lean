module

public import Tmux.Connection
import all Tmux.Scope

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

/-- Submit multiple reviewed native argv items in one {lit}`;`-separated client launch.
All items share one exit status and combined stdout. -/
def rawGroup (c : Connection) (items : Array (Array String)) (options : RequestOptions := {}) :
    TmuxIO NativeOutput := do
  let b ← budget options
  let checked ← TmuxIO.ofExcept (items.mapM fun words => Native.prepare c.daemon.version words true)
  return ⟨← execute c b checked true⟩

/--
Submit one unreviewed native argv item without consulting the command allowlist or release
guards. Use this opt-in escape hatch when a tmux command, flag or release behavior is not
covered by {name}`Connection.raw`. No shell interprets the outer arguments, and
{name}`Command.argv` still rejects NUL bytes and escapes trailing {lit}`;` separators.

Because the command is unreviewed, callers must ensure the command is appropriate for the
target daemon. Connection liveness, socket pinning, server generation checks, bounded
output, cancellation, deadlines and {name}`Error.uncertain` post-dispatch error semantics are
all still enforced.
-/
def rawUnchecked (c : Connection) (words : Array String) (options : RequestOptions := {}) :
    TmuxIO NativeOutput := do
  return ⟨← executeUnchecked c (← budget options) #[words] true⟩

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

/-- Create a new window and return bound window and pane handles in one round-trip. -/
def newWindow (c : Connection) (session : SessionRef) (opts : WindowOptions := {})
    (options : RequestOptions := {}) : TmuxIO CreatedWindow := do
  let b ← budget options
  checkRef c session
  let cmd ← TmuxIO.ofExcept (Command.newWindow session.id opts)
  let ids ← submit c b cmd (some session.id.render)
  return bindWindow c ids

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

/-- Validate a pair of optional dimensions ({lit}`-x` / {lit}`-y`), requiring at least one. -/
private def sizeFlags (width height : Option Cells) : TmuxIO (Array String) := do
  let mut flags := #[]
  if let some w := width then flags := flags ++ #["-x", toString w.value]
  if let some h := height then flags := flags ++ #["-y", toString h.value]
  if flags.isEmpty then throw (.invalid "expected width or height cell count")
  return flags

/-- Validate non-empty identifier free of NUL and control characters. -/
private def checkToken (label value : String) : TmuxIO Unit := do
  if value.isEmpty || value.contains '\x00' ||
      value.toList.any (fun ch => ch.isWhitespace || ch.toNat < 32 || ch.toNat == 127) then
    throw (.invalid s!"invalid {label}")

/-- Resize one pane along a direction by a positive cell count. -/
def resizePane (c : Connection) (p : PaneRef) (dir : ResizeDirection) (amount : Cells)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c p
  submit c b (Command.resizePane p.id dir amount) (some p.id.render)

/-- Resize one pane to an explicit width and/or height in cells. -/
def resizePaneTo (c : Connection) (p : PaneRef) (width height : Option Cells := none)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c p
  let dims ← sizeFlags width height
  let _ ← execute c b #[#["resize-pane", "-t", p.id.render] ++ dims] true (some p.id.render)

/-- Resize one window to an explicit width and/or height in cells. -/
def resizeWindow (c : Connection) (w : WindowRef) (width height : Option Cells := none)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c w
  let dims ← sizeFlags width height
  let _ ← execute c b #[#["resize-window", "-t", w.id.render] ++ dims] true (some w.id.render)

/-- Swap two distinct panes. Set {lit}`follow` to move focus to the swapped position. -/
def swapPane (c : Connection) (source destination : PaneRef) (follow := false)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c source
  checkRef c destination
  if source.id == destination.id then throw (.invalid "cannot swap a pane with itself")
  let keep := if follow then #[] else #["-d"]
  let _ ← execute c b #[#["swap-pane"] ++ keep ++ #["-s", source.id.render,
    "-t", destination.id.render]] true (some source.id.render) (some destination.id.render)

/-- Swap two distinct windows. Set {lit}`follow` to follow the swapped slot. -/
def swapWindow (c : Connection) (source destination : WindowRef) (follow := false)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c source
  checkRef c destination
  if source.id == destination.id then throw (.invalid "cannot swap a window with itself")
  let keep := if follow then #[] else #["-d"]
  let _ ← execute c b #[#["swap-window"] ++ keep ++ #["-s", source.id.render,
    "-t", destination.id.render]] true (some source.id.render) (some destination.id.render)

/-- Restart a pane's command cleanly, optionally replacing directory, env or program. -/
def respawnPane (c : Connection) (p : PaneRef) (opts : RespawnOptions := {})
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c p
  let cmd ← TmuxIO.ofExcept (Command.respawnPane p.id opts)
  submit c b cmd (some p.id.render)

/-- Restart every pane in a window, optionally replacing directory, env or program. -/
def respawnWindow (c : Connection) (w : WindowRef) (opts : RespawnOptions := {})
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c w
  let words ← TmuxIO.ofExcept (Command.respawnWords "respawn-window" w.id.render opts)
  let _ ← execute c b #[words] true (some w.id.render)

/-- Select a physical window in its active session context. -/
def selectWindow (c : Connection) (w : WindowRef) (options : RequestOptions := {}) :
    TmuxIO Unit :=
  targetUnit c w "select-window" #[] options

/-- Rotate pane positions inside a window ({lit}`-U` forward, or {lit}`-D` when {lit}`reverse`). -/
def rotateWindow (c : Connection) (w : WindowRef) (reverse := false)
    (options : RequestOptions := {}) : TmuxIO Unit :=
  targetUnit c w "rotate-window" #[if reverse then "-D" else "-U"] options

/-- Attach, replace or stop a shell output pipe on one pane. -/
def pipePane (c : Connection) (p : PaneRef) (shellCommand : Option String)
    (onlyIfClosed := false) (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c p
  let cmd ← TmuxIO.ofExcept (Command.pipePane p.id shellCommand onlyIfClosed)
  submit c b cmd (some p.id.render)

/-- Clear scrollback history on one pane. -/
def clearHistory (c : Connection) (p : PaneRef) (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c p
  submit c b (Command.clearHistory p.id) (some p.id.render)

/-- Enter copy mode on one pane, optionally scrolling up by one page ({lit}`-u`). -/
def copyMode (c : Connection) (p : PaneRef) (scrollUp := false)
    (options : RequestOptions := {}) : TmuxIO Unit :=
  targetUnit c p "copy-mode" (if scrollUp then #["-u"] else #[]) options

/-- Probe whether an exact session name exists on the connected server without mutating state.
Queries {lit}`list-sessions` instead of {lit}`has-session -t` because tmux still resolves
{lit}`$` session IDs, client names/TTYs, and target delimiters even with an {lit}`=` prefix. -/
def hasSession (c : Connection) (name : String) (options : RequestOptions := {}) :
    TmuxIO Bool := do
  let b ← budget options
  if name.isEmpty || name.contains '\x00' then throw (.invalid "empty or NUL session name")
  let outcome ← (execute c b #[#["list-sessions", "-F", "#{session_name}"]] false).toBaseIO
  match outcome with
  | .ok bytes =>
    let some text := String.fromUTF8? bytes | throw (.protocol "invalid UTF-8 in session list")
    if text.isEmpty then return false
    let trimmed := if text.endsWith "\n" then (text.dropEnd 1).toString else text
    return (trimmed.splitOn "\n").contains name
  | .error (.command f) =>
    if f.exitCode == some 1 && !f.uncertain then return false
    throw (.command f)
  | .error e => throw e

/-- Resolve scope flags and target for {lit}`set-environment` and {lit}`show-environment`. -/
private def envScope (c : Connection) (session : Option SessionRef) :
    TmuxIO (Array String × Option String) := do
  match session with
  | none => pure (#["-g"], none)
  | some s =>
    checkRef c s
    pure (#["-t", s.id.render], some s.id.render)

/-- Validate an environment variable name before passing it to tmux. -/
private def validEnvName (name : String) : TmuxIO Unit := do
  if name.isEmpty || name.contains '=' || name.contains '\x00' then
    throw (.invalid "invalid environment variable name")

/-- Set an environment variable globally ({name}`Option.none`) or on a session. -/
def setEnvironment (c : Connection) (name value : String)
    (session : Option SessionRef := none) (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  validEnvName name
  if value.contains '\x00' then throw (.invalid "NUL in environment variable value")
  let (flags, id) ← envScope c session
  let _ ← execute c b #[#["set-environment"] ++ flags ++ #["--", name, value]] true id

/-- Unset or mark-removed an environment variable globally or on a session ({lit}`-u`). -/
def unsetEnvironment (c : Connection) (name : String)
    (session : Option SessionRef := none) (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  validEnvName name
  let (flags, id) ← envScope c session
  let _ ← execute c b #[#["set-environment", "-u"] ++ flags ++ #["--", name]] true id

/-- Read tmux environment entries globally or for a session.
{name}`Option.none` marks unset ({lit}`-NAME`). -/
def showEnvironment (c : Connection) (session : Option SessionRef := none)
    (options : RequestOptions := {}) : TmuxIO (Array (String × Option String)) := do
  let b ← budget options
  let (flags, id) ← envScope c session
  let bytes ← execute c b #[#["show-environment"] ++ flags] false id
  let some text := String.fromUTF8? bytes | throw (.protocol "invalid UTF-8 in environment")
  if text.isEmpty then return #[]
  let trimmed := if text.endsWith "\n" then (text.dropEnd 1).toString else text
  let mut out := #[]
  for line in trimmed.splitOn "\n" do
    if line.isEmpty then continue
    if line.startsWith "-" then
      out := out.push ((line.drop 1).toString, none)
    else
      match line.splitOn "=" with
      | k :: v :: rest =>
        if k.isEmpty then throw (.protocol "malformed environment line")
        out := out.push (k, some (String.intercalate "=" (v :: rest)))
      | _ => throw (.protocol "malformed environment line")
  return out

/-- Bind one key in {lit}`table` to a native command vector ({lit}`bind-key`).
The bound command words are re-parsed by tmux when the binding fires. -/
def bindKey (c : Connection) (table : String) (key : Key) (command : Array String)
    (repeatKey := false) (note : Option String := none) (options : RequestOptions := {}) :
    TmuxIO Unit := do
  let b ← budget options
  checkToken "key table" table
  if command.isEmpty || command.any (·.contains '\x00') then
    throw (.invalid "invalid command for bind-key")
  let mut args := #["bind-key", "-T", table]
  if repeatKey then args := args.push "-r"
  if let some n := note then
    if n.contains '\x00' then throw (.invalid "NUL in key binding note")
    args := args ++ #["-N", n]
  let _ ← execute c b #[args ++ #["--", key.token] ++ command] true

/-- Remove one key binding from {lit}`table` ({lit}`unbind-key`). -/
def unbindKey (c : Connection) (table : String) (key : Key)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkToken "key table" table
  let _ ← execute c b #[#["unbind-key", "-T", table, "--", key.token]] true

/-- Wait for another tmux client to call {lit}`signalChannel` on {lit}`channel`. -/
def waitForChannel (c : Connection) (channel : String) (options : RequestOptions := {}) :
    TmuxIO Unit := do
  let b ← budget options
  checkToken "wait-for channel" channel
  let _ ← execute c b #[#["wait-for", "--", channel]] true

/-- Wake any clients waiting on {lit}`channel` via {lit}`wait-for -S`. -/
def signalChannel (c : Connection) (channel : String) (options : RequestOptions := {}) :
    TmuxIO Unit := do
  let b ← budget options
  checkToken "wait-for channel" channel
  let _ ← execute c b #[#["wait-for", "-S", "--", channel]] true

/-- Switch a client (or the current client when {lit}`client` is {name}`Option.none`)
to {lit}`session`. -/
def switchClient (c : Connection) (session : SessionRef) (client : Option String := none)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c session
  let mut args := #["switch-client"]
  if let some cl := client then
    checkToken "client name" cl
    args := args ++ #["-c", cl]
  let _ ← execute c b #[args ++ #["-t", session.id.render]] true (some session.id.render)

/-- Detach a named client ({lit}`-t`) or all clients attached to a session ({lit}`-s`). -/
def detachClient (c : Connection) (client : Option String := none)
    (session : Option SessionRef := none) (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  let mut args := #["detach-client"]
  let mut targetId : Option String := none
  if let some s := session then
    checkRef c s
    args := args ++ #["-s", s.id.render]
    targetId := some s.id.render
  if let some cl := client then
    checkToken "client name" cl
    args := args ++ #["-t", cl]
  let _ ← execute c b #[args] true targetId

/-- Display a popup window, optionally targeting a specific pane's client. -/
def displayPopup (c : Connection) (opts : PopupOptions) (target : Option PaneRef := none)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  let id ← match target with
    | some p =>
      checkRef c p
      pure (some p.id)
    | none => pure none
  submit c b (← TmuxIO.ofExcept (Command.displayPopup id opts)) (id.map Id.render)

end Connection
end Tmux
