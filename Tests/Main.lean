import Tests.Diagnostics
import Tests.Query
import Tests.Operations
import Tests.Settings
import Tests.Lifecycle
import Tests.Wire
import Tests.Layout
import Tests.Process
import Tests.Live

/-! Select a counted suite for offline, supervised live or independent borrower tests.
See [the driver commands](../scripts/README.md) for isolation and release selection. -/

open Tests

/-- Native test driver for {lit}`lake test`. -/
def main (args : List String) : IO Unit := do
  let suite : Suite Unit ← match args with
    | [] => pure (core *> queries *> layoutCodec)
    | ["process"] => pure process
    | ["layouts"] => pure layouts
    | ["wire"] => pure wire
    | ["lifecycle"] => pure lifecycle
    | ["settings"] => pure runSettings
    | ["operations"] => pure operations
    | ["live", version] =>
      pure (live version *> liveQuery *> operations *> runSettings *> lifecycle *> wire *> layouts)
    | ["borrow", mode, path, exe, release] => pure (external mode path exe release)
    | ["unsupported"] => pure unsupported
    | ["fail"] => pure (check false "deliberate failure")
    | _ => throw (IO.userError "unknown test suite")
  let (_, count) ← suite.run 0
  if count == 0 then throw (IO.userError "no assertions executed")
  IO.println s!"PASS {count} assertions"
