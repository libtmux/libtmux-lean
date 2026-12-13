import Tmux

/-! Inspect a cancelled request and the outcome of scope cleanup. -/

open Tmux

/-- Request cancellation before the write and check the original title. -/
private def cancelTitle (c : Connection) : TmuxIO Unit := do
  let before ← c.snapshot
  let pane ← TmuxIO.ofExcept (before.panes.one.mapError Error.selection)
  let target ← c.paneRef before pane.id
  let token ← CancelToken.new
  token.cancel
  let write := c.setPaneTitle target "changed" { cancel := some token }
  match ← write.toBaseIO with
  | .error (.cancelled failure) =>
    if failure.uncertain then throw (.cancelled failure)
  | .error e => throw e
  | .ok () => throw (.invalid "unexpected dispatch")
  let after ← c.snapshot
  let some current := after.findPane? target.id | throw (.stale pane.id.render)
  unless current.title == pane.title do throw (.observation "title changed")

/-- Preserve teardown diagnostics even when the body returns an error. -/
def main : IO Unit := do
  let report ← withPrivateServerReport {
    command := .program "/bin/cat" #["-u"]
  } cancelTitle
  for issue in report.cleanup do IO.eprintln issue
  TmuxIO.run (TmuxIO.ofExcept report.result)
  IO.println "Cancelled before dispatch. Title unchanged."
