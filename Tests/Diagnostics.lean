module

import Tmux.Pure
import Tmux
import Tmux.Control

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

/-- error: Unknown identifier `Tmux.Internal.bindRef` -/
#guard_msgs in
example (c : Connection) (id : PaneId) : PaneRef := Tmux.Internal.bindRef c id

/-- error: Unknown identifier `Tmux.Internal.Channel.exchange` -/
#guard_msgs in
example := @Tmux.Internal.Channel.exchange

/-- error: Unknown identifier `Tmux.Internal.Native.prepare` -/
#guard_msgs in
example := @Tmux.Internal.Native.prepare

/-- Generic helper exercising {name}`TmuxClient` over both transports. -/
private def labelGeneric {τ : Type} {out : Type → Type} [TmuxClient τ out]
    (c : τ) (p : PaneRef) : TmuxIO (out Unit) := do
  let cmd ← TmuxIO.ofExcept (Command.setPaneTitle p.id "labeled")
  TmuxClient.run c cmd

example (c : Connection) (p : PaneRef) : TmuxIO Unit := labelGeneric c p
example (c : Control .events) (p : PaneRef) : TmuxIO (Control.Receipt Unit) := labelGeneric c p

/--
error: Application type mismatch: The argument
  c
has type
  Control Control.Delivery.snapshots
but is expected to have type
  Control Control.Delivery.bytes
in the application
  @Control.nextOutput c
-/
#guard_msgs in
example (c : Control .snapshots) : TmuxIO Control.Output := c.nextOutput

/--
error: Application type mismatch: The argument
  "not-a-command"
has type
  String
but is expected to have type
  Command Unit
in the application
  @TmuxClient.run τ out inst✝ c Unit "not-a-command"
-/
#guard_msgs in
example {τ : Type} {out : Type → Type} [TmuxClient τ out] (c : τ) : TmuxIO (out Unit) :=
  TmuxClient.run c "not-a-command"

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
error: Application type mismatch: The argument
  "on"
has type
  String
but is expected to have type
  Bool
in the application
  @Connection.setOption Bool c OptionScope.globalSession OptionKey.mouse "on"
-/
#guard_msgs in
example (c : Connection) : TmuxIO Unit := c.setOption .globalSession .mouse "on"

/--
error: could not synthesize default value for parameter '_valid' using tactics
---
error: Tactic `decide` proved that the proposition
  OptionName.valid "@" = true
is false
-/
#guard_msgs in
example : OptionKey String := .named "@"
