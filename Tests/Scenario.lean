module

public import Tests.Check

/-! Count assertions inside a private server scope without losing tmux errors. -/

public section
open Tmux
namespace Tests

/-- A counted live workload, with a counter shared by the live checks in one server scope. -/
abbrev Scenario := StateT Nat TmuxIO

/-- Fail immediately on the first unexpected observation. -/
def verify (ok : Bool) (label : String) : Scenario Unit := do
  unless ok do throw (Error.invalid s!"failed assertion: {label}")
  modify (· + 1)

/-- Require a preflight rejection with no subprocess launch. -/
def refused (c : Connection) (action : TmuxIO α) (feature : String) : Scenario Unit := do
  let before ← c.clientCount
  match ← action.toBaseIO with
  | .error (.unsupported actual _) =>
    verify (feature == actual) s!"expected {feature}, got {actual}"
  | .error e => throw (Error.invalid s!"{feature} failed with {e}")
  | .ok _ => throw (Error.invalid s!"unexpected success for {feature}")
  verify ((← c.clientCount) == before) s!"{feature} launched a client"

/-- Hold a pane open with no interactive shell configuration. -/
def cat : Program := .program "/bin/cat" #["-u"]

/-- Count only assertions in a server body that also passed cleanup. -/
def scenario (work : Connection → Scenario Unit) (opts : PrivateOptions := { command := cat }) :
    Suite Unit := do
  let (_, n) ← TmuxIO.run <| withPrivateServer opts fun c => (work c).run 0
  if n == 0 then throw (IO.userError "empty live scenario")
  modify (· + n)

/-- Single initial fixture target. -/
def initialPane (c : Connection) : TmuxIO PaneRef := do
  let s ← c.snapshot
  let p ← TmuxIO.ofExcept (s.panes.one.mapError Error.selection)
  c.paneRef s p.id

end Tests
