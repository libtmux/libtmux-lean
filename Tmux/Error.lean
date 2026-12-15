module

/-! Error values shared by offline decoders and live operations. -/

public section
namespace Tmux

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
  | unsupported (feature version : String)
  /-- A schema or protocol constraint failed. -/
  | decode (cause : DecodeError)
  /-- No server socket was present at the requested path. -/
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
