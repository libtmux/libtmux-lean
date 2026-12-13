module

public import Tmux

/-! Shared assertions for the package's pure and live tests. -/

public section
namespace Tests

/-- Test actions count executed checks and abort immediately on the first failure. -/
abbrev Suite := StateRefT Nat IO

/-- Assert an observable condition with a failure label. -/
def check (ok : Bool) (label : String) : Suite Unit := do
  unless ok do throw (IO.userError s!"assertion failed: {label}")
  modify (· + 1)

/-- Require a successful pure conversion. -/
def must {ε α : Type} [ToString ε] (result : Except ε α) : IO α :=
  IO.ofExcept result

/-- Require a monadic action to fail for the stated reason. -/
def rejects (action : Tmux.TmuxIO α) (accept : Tmux.Error → Bool) (label : String) :
    Suite Unit := do
  match ← action.toBaseIO with
  | .ok _ => check false label
  | .error e => check (accept e) s!"{label} (got {e})"

end Tests
