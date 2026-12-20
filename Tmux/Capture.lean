module

public import Tmux.Operations
public import Tmux.Protocol.Argument
import all Tmux.Scope

/-! Capture the visible grid and request process details separately from stable FORMAT
records. Unframed payloads require an observable boundary with the server's hook output. -/

public section
namespace Tmux

/-- Settings for the visible screen, with optional history above the screen. -/
structure CaptureOptions where
  /-- Join soft-wrapped grid lines. -/
  joinWrapped : Bool := false
  /-- Number of history lines to include. -/
  history : Nat := 0
  /-- Include terminal attribute escape sequences. -/
  attributes : Bool := false
  /-- Keep trailing spaces for used lines. -/
  keepSpaces : Bool := false
  /-- Stop at the last used cell. Requires 3.4. -/
  trimUnused : Bool := false
  /-- Prefix rows with native line flags. Requires 3.7. -/
  lineFlags : Bool := false

/-- Process information can change between lookups. Never count and reread it. -/
inductive ProcessField where
  /-- Current process path, as reported by tmux. -/
  | path
  /-- Foreground command name, as reported by tmux. -/
  | command

/-- Map the closed process field catalog to one native callback per requested value. -/
private def fieldName : ProcessField → String
  | .path => "pane_current_path"
  | .command => "pane_current_command"

namespace Internal

/-- Observe global and target-specific hook definitions in the same client queue as a
scalar request. A bare global hook name followed by LF denotes an empty hook array. -/
def hookChecks (names : Array String) (target : String) : Array (Array String) := Id.run do
  let mut commands := #[]
  for name in names do
    commands := commands.push #["show-hooks", "-g", name]
    commands := commands.push #["show-hooks", "-t", target, name]
  return commands

/-- Require an exact header. A configured hook or additional messages invalidate it. -/
def afterHeader (bytes : ByteArray) (expected : String) : Except Error ByteArray := do
  let header := expected.toUTF8
  unless bytes.extract 0 header.size == header do
    throw (.protocol "cannot isolate reply from hooks or a changed target")
  return bytes.extract header.size bytes.size

/-- The global array always prints its bare name when empty. A local override
prints a second bare name after its last sparse entry is removed. A populated array
prints indexed entries, which must never be mistaken for a payload witness. -/
def afterHooks (bytes : ByteArray) (names : Array String) : Except Error ByteArray := do
  let mut rest := bytes
  for name in names do
    let header := name ++ "\n"
    rest ← afterHeader rest header
    if rest.extract 0 header.utf8ByteSize == header.toUTF8 then
      rest := rest.extract header.utf8ByteSize rest.size
  return rest

/-- Decode a single LF-terminated printing without trimming the value. -/
def printed (bytes : ByteArray) : Except Error ByteArray := do
  unless bytes[bytes.size - 1]? == some 10 do throw (.protocol "missing printer LF")
  return bytes.extract 0 (bytes.size - 1)

/-- Reject invalid UTF-8 after record boundaries have been established. -/
def text (label : String) (bytes : ByteArray) : Except Error String := do
  let some value := String.fromUTF8? bytes | throw (.decode ⟨label, 0, "UTF-8", 0⟩)
  return value

end Internal
end Tmux
end

namespace Tmux.Internal

/--
Generate a printed capture for one explicit pane without changing the server's paste buffers.
-/
def captureArgs (id : String) (opts : CaptureOptions) : Array String := Id.run do
  let mut args := #["capture-pane", "-p", "-t", id]
  if opts.joinWrapped then args := args.push "-J"
  if opts.attributes then args := args.push "-e"
  if opts.keepSpaces then args := args.push "-N"
  if opts.trimUnused then args := args.push "-T"
  if opts.lineFlags then args := args.push "-F"
  if opts.history != 0 then args := args ++ #["-S", "-" ++ toString opts.history]
  return args

end Tmux.Internal

public section
namespace Tmux
namespace Internal

/-- Validate identity and liveness on both sides of a capture. All items are queued
together. No client splits or trims the pane payload into lines before validation. -/
def capture (c : Connection) (b : Budget) (pane : PaneRef) (opts : CaptureOptions) :
    TmuxIO ByteArray := do
  checkRef c pane
  let id := pane.id.render
  let names := #["after-capture-pane", "after-display-message"]
  let hooks := hookChecks names id
  let witness := #["display-message", "-p", "-t", id, "pane=#{pane_id}/#{pane_dead}"]
  let items := hooks ++ #[witness, captureArgs id opts, witness]
  let bytes ← execute c b items false (some id)
  let body ← TmuxIO.ofExcept (afterHooks bytes names)
  let alive := "pane=" ++ id ++ "/0\n"
  let dead := ("pane=" ++ id ++ "/1\n").toUTF8
  if body.extract 0 dead.size == dead then throw (.stale id)
  let grid ← TmuxIO.ofExcept (afterHeader body alive)
  let stop := grid.size - alive.utf8ByteSize
  let trailing := grid.extract stop grid.size
  if trailing == dead then throw (.stale id)
  unless trailing == alive.toUTF8 do throw (.protocol "lost capture witness")
  return grid.extract 0 stop

end Internal

namespace Connection
open Internal

/--
Read the visible terminal grid, including row endings. A hook that can add text to this
client's stream makes the output ambiguous. Use {name}`Connection.raw` only if the caller
can distinguish the owner's messages from the pane contents.
-/
def captureBytes (c : Connection) (pane : PaneRef) (opts : CaptureOptions := {})
    (options : RequestOptions := {}) : TmuxIO ByteArray := do
  capture c (← budget options) pane opts

/-- Decode {name}`Connection.captureBytes` as UTF-8. Invalid text raises {name}`Error.decode`. -/
def captureText (c : Connection) (pane : PaneRef) (opts : CaptureOptions := {})
    (options : RequestOptions := {}) : TmuxIO String := do
  TmuxIO.ofExcept (text "capture-pane" (← c.captureBytes pane opts options))

/-- Poll joined screen text with a single monotonic deadline. This never attaches a
client. A retained dead pane cannot satisfy the condition from its old screen.
A match establishes only what {name}`Connection.captureText` could read from the screen.
It does not establish completion of the foreground process. -/
def waitForText (c : Connection) (pane : PaneRef) (needle : String)
    (options : RequestOptions := {}) : TmuxIO String := do
  let b ← budget options
  if needle.isEmpty then throw (.invalid "empty wait condition")
  repeat
    b.check "wait for text"
    let bytes ← capture c b pane { joinWrapped := true }
    let screen ← TmuxIO.ofExcept (text "capture-pane" bytes)
    b.check "wait for text" .response
    if screen.contains needle then return screen
    pause b.untilMs 10 b.cancel
  throw (.protocol "wait ended without a result")

/-- Poll a caller predicate with one monotonic outer deadline and cancellation check per attempt.
Return {name}`Option.some` with a value to stop, or {name}`Option.none` to keep polling.
The {lit}`probe` callback manages its own per-attempt {name}`RequestOptions`. -/
def waitFor (c : Connection) (probe : Connection → TmuxIO (Option α))
    (options : RequestOptions := {}) : TmuxIO α := do
  let b ← budget options
  repeat
    b.check "wait for predicate"
    if let some found ← probe c then
      b.check "wait for predicate" .response
      return found
    pause b.untilMs 10 b.cancel
  throw (.protocol "wait ended without a result")

/-- Read one process observation with a target witness. Refuse printers known to
transform control bytes. The empty string remains a distinct native result. -/
def processField (c : Connection) (pane : PaneRef) (field : ProcessField)
    (options : RequestOptions := {}) : TmuxIO String := do
  let b ← budget options
  checkRef c pane
  let v := c.daemon.version
  if v.atLeast (.stable 4) && !v.atLeast (.stable 6) then
    throw (.unsupported (.native .bytePreservingProcessField) v)
  let id := pane.id.render
  let format := "#{pane_id}\n#{" ++ fieldName field ++ "}"
  let items := hookChecks #["after-display-message"] id ++
    #[#["display-message", "-p", "-t", id, format]]
  let bytes ← execute c b items false (some id)
  let isolated ← TmuxIO.ofExcept (afterHooks bytes #["after-display-message"])
  let data ← TmuxIO.ofExcept (afterHeader isolated (id ++ "\n"))
  TmuxIO.ofExcept (text (fieldName field) (← TmuxIO.ofExcept (printed data)))

/-- Read each contextual occurrence once with tmux's argument escapes. Equal duplicates
collapse. Conflicts or malformed rows invalidate the observation. Requires tmux 3.7. -/
def processFields (c : Connection) (field : ProcessField) (options : RequestOptions := {}) :
    TmuxIO (Array (PaneId × String)) := do
  let b ← budget options
  let v := c.daemon.version
  unless v.atLeast (.stable 7) do throw (.unsupported (.native .argumentEscapingFormat) v)
  let format := "#{pane_id}\t#{q/a:" ++ fieldName field ++ "}"
  let bytes ← execute c b #[#["list-panes", "-a", "-F", format]] false
  let payload ← TmuxIO.ofExcept (printed bytes)
  let rows := (← TmuxIO.ofExcept (text "list-panes" payload)).splitOn "\n"
  let mut table : Table PaneId (PaneId × String) := {}
  for row in rows do
    let [token, arg] := row.splitOn "\t" | throw (.protocol "expected ID and process field")
    let some id := Id.parse? .pane token | throw (.protocol "invalid pane ID")
    let decoded ← TmuxIO.ofExcept (Protocol.argument arg.toUTF8)
    let value ← TmuxIO.ofExcept (text (fieldName field) decoded)
    table ← TmuxIO.ofExcept (table.add id (id, value))
  return table.rows

end Connection
end Tmux
