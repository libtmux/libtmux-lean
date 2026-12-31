module

public import Tmux.Support.Versions

/-! Error values shared by offline decoders and live operations. -/

public section
namespace Tmux

/-- Optional features with a tested stable release boundary. -/
inductive Capability where
  /-- A persistent session attachment with guarded replies. -/
  | control
  /-- Stop and restart the delivery of pane output to this client. -/
  | controlPaneOff
  /-- Exact named buffer deletion. -/
  | deleteNamed
  /-- Exact named buffer rename. -/
  | renameBuffer
  /-- Safe native rejection of a layout without a checksum. -/
  | rejectMissingChecksum
  /-- Apply a version 2 JSON layout. -/
  | jsonLayout
  /-- Mirrored main layouts. -/
  | mirroredLayout
  /-- Omit unused cells in a capture. -/
  | trimCapture
  /-- Include line flags in a capture. -/
  | lineFlags
  /-- Format rows of key bindings. -/
  | keyFormat
  /-- Set a border style on a single pane. -/
  | paneBorder
  /-- Start a program from an argument vector that no shell reads.

  versionadded: 0.3.0 -/
  | programArgv
  /-- Run a program in a pane the call creates, report how it ended and remove the pane.

  versionadded: 0.3.0 -/
  | programOwned
deriving Repr, DecidableEq

/-- Exact release exceptions for native command behavior. -/
inductive Defect where
  /-- Job output goes to a pane. -/
  | jobOutput
  /-- Break loses the requested name or fails. -/
  | breakName
  /-- The old percent flag reads a different argument. -/
  | splitPercent
  /-- Names with separators are rejected. -/
  | separators
deriving Repr, DecidableEq

/-- Native command flags or encodings guarded outside the compatibility matrix list. -/
inductive NativeFeature where
  /-- Modal panes and their FORMAT flag (3.8+). -/
  | modalPanes
  /-- Literal pane titles without backslash escaping or empty-title bug. -/
  | literalTitle
  /-- Literal buffer names without backslash escaping on 3.7+. -/
  | literalBufferName
  /-- Floating panes ({lit}`new-pane`, 3.7+). -/
  | floatingPanes
  /-- {lit}`new-window -E` (3.8+). -/
  | newWindowEmpty
  /-- {lit}`clear-history -H` (3.4+). -/
  | clearHistoryHyperlink
  /-- {lit}`copy-mode -d` (3.5+). -/
  | copyModeDiscard
  /-- {lit}`copy-mode -S` (3.6+). -/
  | copyModeScroll
  /-- {lit}`copy-mode -k` (3.8+). -/
  | copyModeKey
  /-- {lit}`respawn-pane -E` (3.8+). -/
  | respawnPaneEmpty
  /-- {lit}`respawn-window -E` (3.8+). -/
  | respawnWindowEmpty
  /-- {lit}`display-popup -k, -N` (3.6+). -/
  | displayPopupFlags
  /-- {lit}`wait-for` options {lit}`-E, -F, -l, -v, -w` (3.8+). -/
  | waitForOptions
  /-- {lit}`switch-client -O` (3.7+). -/
  | switchClientOverlay
  /-- {lit}`send-keys -c, -K` (3.4+). -/
  | sendKeysFlags
  /-- Byte-preserving process field printer (refused on 3.4-3.5). -/
  | bytePreservingProcessField
  /-- {lit}`q/a:` argument escaping format modifier (3.7+). -/
  | argumentEscapingFormat
  /-- Restoring a legacy floating layout. -/
  | restoreLegacyFloatingLayout
  /-- Restoring a layout over legacy floating panes. -/
  | restoreOverLegacyFloatingPanes
deriving Repr, DecidableEq

/-- Structured identifier for an unsupported capability, avoided defect or native flag. -/
inductive UnsupportedFeature where
  /-- Versioned capability from the compatibility matrix. -/
  | capability (cap : Capability)
  /-- Known tmux defect avoided on exact releases. -/
  | defect (defect : Defect)
  /-- Native flag or feature guard. -/
  | native (feature : NativeFeature)
deriving Repr, DecidableEq

/-- Shared capability identifier matching {lit}`capabilities.json`. -/
def Capability.id : Capability → String
  | .control => "control-mode"
  | .controlPaneOff => "control-pane-off"
  | .deleteNamed => "buffer-delete-named"
  | .renameBuffer => "buffer-rename"
  | .rejectMissingChecksum => "layout-without-checksum"
  | .jsonLayout => "layout-json"
  | .mirroredLayout => "layout-mirrored-main"
  | .trimCapture => "capture-trim-blank-cells"
  | .lineFlags => "capture-line-flags"
  | .keyFormat => "list-keys-format"
  | .paneBorder => "pane-border-style-per-pane"
  | .programArgv => "program-argv"
  | .programOwned => "program-owned"

/-- Shared workaround identifier matching {lit}`capabilities.json`. -/
def Defect.id : Defect → String
  | .jobOutput => "run-shell-output-in-copy-mode"
  | .breakName => "break-pane-misnames-windows"
  | .splitPercent => "split-window-percent-size"
  | .separators => "name-separators-rejected"

/-- Human-readable label for a guarded native flag or encoding. -/
def NativeFeature.id : NativeFeature → String
  | .modalPanes => "modal panes"
  | .literalTitle => "literal title"
  | .literalBufferName => "literal buffer name"
  | .floatingPanes => "floating panes"
  | .newWindowEmpty => "new-window -E"
  | .clearHistoryHyperlink => "clear-history -H"
  | .copyModeDiscard => "copy-mode -d"
  | .copyModeScroll => "copy-mode -S"
  | .copyModeKey => "copy-mode -k"
  | .respawnPaneEmpty => "respawn-pane -E"
  | .respawnWindowEmpty => "respawn-window -E"
  | .displayPopupFlags => "display-popup -k/-N"
  | .waitForOptions => "wait-for options"
  | .switchClientOverlay => "switch-client -O"
  | .sendKeysFlags => "send-keys -c/-K"
  | .bytePreservingProcessField => "byte-preserving process field"
  | .argumentEscapingFormat => "q/a"
  | .restoreLegacyFloatingLayout => "restore legacy floating layout"
  | .restoreOverLegacyFloatingPanes => "restore over legacy floating panes"

/-- Stable identifier matching {lit}`capabilities.json` or the native feature label. -/
def UnsupportedFeature.id : UnsupportedFeature → String
  | .capability c => c.id
  | .defect d => d.id
  | .native n => n.id

/-- Format an unsupported feature using its stable identifier. -/
instance : ToString UnsupportedFeature := ⟨UnsupportedFeature.id⟩

/-- A selection that cannot supply exactly one row. -/
inductive CardinalityError where
  /-- No matching row. -/
  | empty
  /-- More than one matching row, with the exact count. -/
  | many (count : Nat)
deriving Repr, DecidableEq

/-- Multiple rows matched an optional single-row lookup. -/
structure TooMany where
  /-- Number of matches. -/
  count : Nat
deriving Repr, DecidableEq

/-- Where a live request stopped. -/
inductive Stage where
  /-- Waiting for a connection or validating a request. -/
  | prepare
  /-- Reading the identity of the daemon. -/
  | qualify
  /-- Starting the requested program. -/
  | launch
  /-- The child may already have submitted a command. -/
  | dispatch
  /-- Converting a reply to the expected result. -/
  | response
  /-- Closing an owned resource. -/
  | cleanup
deriving Repr, DecidableEq

/-- A program result. The command name excludes arguments and pane contents. -/
structure Failure where
  /-- First verb of the affected command. -/
  command : String
  /-- Last known stage. -/
  stage : Stage
  /-- Exit status when the child has exited. -/
  exitCode : Option UInt32 := none
  /-- Capped stderr. Inspect explicitly as it may contain private data. -/
  stderr : ByteArray := .empty
  /-- Whether the effect must be reconciled before a retry. -/
  uncertain : Bool := false
  /-- Native ID if the failed operation was targeted. -/
  target : Option String := none
  /-- Qualified daemon PID, start time and release when available. -/
  daemon : Option (Nat × Nat × String) := none

/-- A failure at an exact byte boundary. Row numbers start at zero. -/
structure DecodeError where
  /-- Schema field or protocol component. -/
  field : String
  /-- Offset in the original bytes. -/
  offset : Nat
  /-- Required syntax or constraint. -/
  expected : String
  /-- Row index, when decoding a table. -/
  row : Nat := 0
deriving Repr, DecidableEq

/-- Errors a caller can handle without matching tmux's localized messages. -/
inductive Error where
  /-- Argument rejected before dispatch. -/
  | invalid (reason : String)
  /-- Selection had the wrong number of rows. -/
  | selection (cause : CardinalityError)
  /-- The observed daemon or proposed starter is too old or a prerelease. -/
  | unsupportedVersion (version : String)
  /-- This operation is unavailable on the qualified daemon. -/
  | unsupported (feature : UnsupportedFeature) (version : Version)
  /-- A schema or protocol constraint failed. -/
  | decode (cause : DecodeError)
  /-- No server socket was present at the requested path. An owned program also raises this
  when its daemon ended or another one took the socket. -/
  | absent
  /-- The server did not supply trustworthy identity evidence. -/
  | identity (reason : String)
  /-- Rows disagree or do not cover the requested graph. -/
  | observation (reason : String)
  /-- The observation came from another connection or an offline graph. -/
  | wrongConnection
  /-- A known target or its generation disappeared. -/
  | stale (target : String)
  /-- A captured connection escaped its scope. -/
  | closed
  /-- IO failed outside a client process. -/
  | io (reason : String)
  /-- The request could not be started. -/
  | launch (command reason : String)
  /-- An unsuccessful command with an attributable result. -/
  | command (failure : Failure)
  /-- An output budget was exhausted. -/
  | overflow (failure : Failure)
  /-- Monotonic timeout, including time spent waiting to dispatch. -/
  | deadline (failure : Failure)
  /-- Explicit or cooperative cancellation. -/
  | cancelled (failure : Failure)
  /-- The client cannot confirm the outcome of a dispatched effect. -/
  | uncertain (failure : Failure) (reason : String)
  /-- Protocol framing, origin or delivery guarantee was lost. -/
  | protocol (reason : String)
  /-- A scoped body may have failed independently of cleanup. -/
  | cleanup (body : Option Error) (issues : Array String)

/-- Describe a failure without logging raw stdout, stderr or command arguments. -/
def Failure.describe (f : Failure) : String :=
  s!"{f.command} during {repr f.stage}" ++
    (f.exitCode.map (fun n => s!" (exit {n})")).getD "" ++
    if f.uncertain then " (outcome unknown)" else ""

/-- Summarize the failed operation while leaving structured evidence available for recovery. -/
instance : ToString Error where
  toString
    | .invalid msg => "invalid request: " ++ msg
    | .selection why => s!"selection: {repr why}"
    | .unsupportedVersion v => "unsupported tmux version " ++ v
    | .unsupported feature v => s!"{feature} unavailable on tmux {v}"
    | .decode d => s!"row {d.row}, {d.field} at byte {d.offset}: expected {d.expected}"
    | .absent => "server socket absent"
    | .identity msg => "cannot identify server: " ++ msg
    | .observation msg => "inconsistent snapshot: " ++ msg
    | .wrongConnection => "different snapshot origin"
    | .stale t => "stale target " ++ t
    | .closed => "connection scope ended"
    | .io msg => "IO: " ++ msg
    | .launch cmd msg => s!"cannot launch {cmd}: {msg}"
    | .command f => "command failed: " ++ f.describe
    | .overflow f => "output limit: " ++ f.describe
    | .deadline f => "deadline: " ++ f.describe
    | .cancelled f => "cancelled: " ++ f.describe
    | .uncertain f msg => f.describe ++ ": " ++ msg
    | .protocol msg => "protocol: " ++ msg
    | .cleanup body issues =>
      (if body.isSome then "body and cleanup failed: " else "cleanup failed: ") ++
        String.intercalate ", " issues.toList

/-- The single effect channel for tmux client operations. -/
abbrev TmuxIO := EIO Error

/-- Lift a checked pure result into a live computation. -/
def TmuxIO.ofExcept : Except Error α → TmuxIO α
  | .ok a => pure a
  | .error e => throw e

/-- Translate system failures at an IO boundary. -/
def TmuxIO.ofIO (action : IO α) : TmuxIO α :=
  IO.toEIO (fun e => .io e.toString) action

/-- Lift a checked tmux result directly into {name}`TmuxIO`. -/
instance : MonadLift (Except Error) TmuxIO :=
  ⟨TmuxIO.ofExcept⟩

/-- Lift {name}`IO` actions directly into {name}`TmuxIO`, wrapping failures in {name}`Error.io`. -/
instance : MonadLift IO TmuxIO :=
  ⟨TmuxIO.ofIO⟩

/-- Lift a required-singleton selection error into {name}`TmuxIO` as {name}`Error.selection`. -/
instance : MonadLift (Except CardinalityError) TmuxIO where
  monadLift r := TmuxIO.ofExcept (r.mapError .selection)

/-- Lift an optional-singleton selection error into {name}`TmuxIO` as {name}`Error.selection`. -/
instance : MonadLift (Except TooMany) TmuxIO where
  monadLift r := TmuxIO.ofExcept (r.mapError fun e => .selection (.many e.count))

/-- Convert an uncaught tmux failure to a redacted IO error at a program boundary. -/
def TmuxIO.run (action : TmuxIO α) : IO α := do
  match ← action.toBaseIO with
  | .ok x => return x
  | .error e => throw (IO.userError (toString e))

end Tmux
