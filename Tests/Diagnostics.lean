import Tmux.Pure
import Tmux

/-! Keep common caller mistakes in the same compilation as the offline suite.
The diagnostic points at the offending value even when both IDs contain a natural number. -/

open Tmux

/--
error: Type mismatch
  id
has type
  WindowId
but is expected to have type
  PaneId
-/
#guard_msgs in
example (id : WindowId) : PaneId := id

/--
error: Application type mismatch: The argument
  PaneField.width
has type
  PaneField Nat
but is expected to have type
  PaneField String
in the application
  PanePred.textPrefix PaneField.width
-/
#guard_msgs in
example : PanePred := .textPrefix .width "100"

/--
error: Type mismatch
  Format.paneId
has type
  Format.Schema Format.Source.panes PaneId
but is expected to have type
  Format.Schema Format.Source.windows PaneId
-/
#guard_msgs in
example : Format.Schema .windows PaneId := Format.paneId

/--
error: could not synthesize default value for parameter 'nonempty' using tactics
---
error: Tactic `decide` proved that the proposition
  0 < #[].size
is false
-/
#guard_msgs in
example : Program := .program "/bin/cat" #[]

/-- error: Unknown identifier `Tmux.Internal.issued` -/
#guard_msgs in
example (c : Connection) (id : PaneId) : PaneRef := Tmux.Internal.issued c id

/--
error: Type mismatch
  IO.println "x"
has type
  IO Unit
but is expected to have type
  TmuxIO Unit
-/
#guard_msgs in
example : TmuxIO Unit := do IO.println "x"

/--
error: could not synthesize default value for parameter '_valid' using tactics
---
error: Tactic `decide` proved that the proposition
  Format.FieldName.valid "bad{field" = true
is false
-/
#guard_msgs in
example : Format.FieldName := .ofString "bad{field"

/--
error: could not synthesize default value for parameter '_valid' using tactics
---
error: Tactic `decide` proved that the proposition
  Key.validToken "bad key" = true
is false
-/
#guard_msgs in
example : Key := .named "bad key"

/--
error: could not synthesize default value for parameter '_valid' using tactics
---
error: Tactic `decide` proved that the proposition
  HookName.valid "bad[0]" = true
is false
-/
#guard_msgs in
example : Hook := .named "bad[0]"

/--
error: could not synthesize default value for parameter '_valid' using tactics
---
error: Tactic `decide` proved that the proposition
  OptionName.valid "@" = true
is false
-/
#guard_msgs in
example : OptionKey := .named "@"
