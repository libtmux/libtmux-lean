import Tests.Diagnostics
import Tests.ControlProtocol
import Tests.Control
import Tests.Query
import Tests.Operations
import Tests.Settings
import Tests.Lifecycle
import Tests.Wire
import Tests.Layout
import Tests.Process
import Tests.ControlPipe
import Tests.Live
import Tests.Program

/-! Select a counted suite for offline, supervised live or independent borrower tests.
See [the driver commands](../scripts/README.md) for isolation and release selection. -/

open Tests

/-- Native test driver for {lit}`lake test`. -/
def main (args : List String) : IO Unit := do
  let suite : Suite Unit ← match args with
    | [] => pure (core *> queries *> layoutCodec *> controlProtocol *> programCodec)
    | ["control"] => pure control
    | ["process"] => pure (process *> controlPipe)
    | ["control-pipe"] => pure controlPipe
    | ["layouts"] => pure layouts
    | ["wire"] => pure wire
    | ["lifecycle"] => pure lifecycle
    | ["settings"] => pure runSettings
    | ["operations"] => pure operations
    | ["programs"] => pure programs
    | ["live", version] =>
      pure (live version *> liveQuery *> operations *> runSettings *>
        lifecycle *> wire *> layouts *> control *> programs)
    | ["borrow", mode, path, exe, release, client] =>
      pure (external mode path exe release client)
    | ["unsupported"] => pure unsupported
    | ["fail"] => pure (check false "deliberate failure")
    | _ => throw (IO.userError "unknown test suite")
  let (_, count) ← suite.run 0
  if count == 0 then throw (IO.userError "no assertions executed")
  IO.println s!"PASS {count} assertions"
