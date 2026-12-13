import Tmux

/-!
Run overlapping connection lifetimes using only the installed public interface.
Use {lit}`scripts/Live.lean` to check for leaked children and directories after all rounds.
-/

open Tmux

/-- Queue reads beside an already cancelled title change on the same connection. -/
private def concurrentReads (c : Connection) (target : PaneRef) (label : String) :
    TmuxIO Unit := do
  let token ← CancelToken.new
  token.cancel
  let first ← BaseIO.asTask (c.project Format.paneTitle).toBaseIO .dedicated
  let blocked ← BaseIO.asTask
    (c.setPaneTitle target "cancelled" { cancel := some token }).toBaseIO .dedicated
  let last ← BaseIO.asTask (c.project Format.paneTitle).toBaseIO .dedicated
  let outcomes ← IO.wait first
  let result ← IO.wait blocked
  let next ← IO.wait last
  let .error (.cancelled failure) := result | throw (.invalid "expected cancellation")
  if failure.uncertain then throw (.invalid "cancelled mutation was dispatched")
  for titles in [outcomes, next] do
    unless (← TmuxIO.ofExcept titles) == #[label] do
      throw (.observation "different owner or cancelled title")

/-- Borrow and release a connection, then continue to read through the original owner. -/
private def exercise (owner : Connection) (label : String) : TmuxIO Unit := do
  let s ← owner.snapshot
  let pane ← TmuxIO.ofExcept (s.panes.one.mapError Error.selection)
  let target ← owner.paneRef s pane.id
  owner.setPaneTitle target label
  withConnection { endpoint := owner.endpoint } fun guest => do
    let .error .wrongConnection ← (guest.setPaneTitle target "foreign").toBaseIO
      | throw (.invalid "borrower accepted owner's target")
    unless (← guest.project Format.paneTitle) == #[label] do
      throw (.observation "unexpected daemon")
  concurrentReads owner target label

/-- Report failure only after all cleanup has run, including the deliberate callback error. -/
private def cycleOwner (label : String) (failBody : Bool) : IO System.FilePath := do
  let address ← IO.mkRef (none : Option System.FilePath)
  let report ← withPrivateServerReport { command := .program "/bin/cat" #["-u"] } fun c => do
    address.set (some c.endpoint.path)
    exercise c label
    if failBody then throw (.invalid "intentional exit")
  unless report.cleanup.isEmpty do throw (IO.userError s!"{label} cleanup {report.cleanup}")
  match report.body with
  | .ok () => if failBody then throw (IO.userError "lost callback failure")
  | .error (.invalid "intentional exit") => unless failBody do throw (IO.userError "wrong owner")
  | .error e => throw (IO.userError s!"{label} failed with {e}")
  let some socket ← address.get | throw (IO.userError "owner did not start")
  if ← socket.pathExists then throw (IO.userError "socket survived")
  if let some dir := socket.parent then
    if ← dir.pathExists then throw (IO.userError "private directory survived")
  return socket

/-- Start three owners per round. Join every worker before propagating a failed assertion. -/
def main : IO Unit := do
  let mut seen := #[]
  for round in [:3] do
    let mut jobs := #[]
    for n in [:3] do
      let run := cycleOwner s!"scope-{round}-{n}" (n == round)
      jobs := jobs.push (← IO.asTask run .dedicated)
    let results ← jobs.mapM fun job => do pure (← IO.wait job)
    for result in results do
      let socket ← IO.ofExcept result
      if seen.contains socket then throw (IO.userError "reused socket")
      seen := seen.push socket
  unless seen.size == 9 do throw (IO.userError "incomplete stress run")
  IO.println s!"Closed {seen.size} private servers after concurrent requests"
