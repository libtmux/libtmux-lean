import Tests.Query
import Tests.Operations
import Tests.Settings
import Tests.Lifecycle
import Tests.Wire
import Tests.Layout
import Tests.Process
import Tests.Live

open Tests

/-- Native test driver for `lake test`. -/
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
