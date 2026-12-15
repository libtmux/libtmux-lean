import Tmux

/-! Resolve a shared pane once and reject a stale target. -/

open Tmux

/-- Stops the program on an unexpected observation. -/
private def requireThat (condition : Bool) (reason : String) : TmuxIO Unit := do
  unless condition do throw (.invalid reason)

/-- Labels one pane, then checks the error after removal. -/
private def labelPane (c : Connection) : TmuxIO Unit := do
  let initial ← c.snapshot
  let window ← TmuxIO.ofExcept (initial.windows.one.mapError Error.selection)
  let original ← c.windowRef initial window.id
  let guest ← c.createSession {
    name := "guest", width := 80
    command := .program "/bin/cat" #["-u"]
  }
  c.linkWindow original guest 7

  let before ← c.snapshot
  let launches ← c.clientCount
  let selected := before.panes.filter fun p =>
    p.active && decide (p.width ≥ 100)
  let row ← TmuxIO.ofExcept (selected.one.mapError Error.selection)
  let target ← c.paneRef before row.id
  requireThat ((← c.clientCount) == launches) "selection launched a client"
  requireThat (before.paneOccurrences.size == 3 && before.panes.size == 2)
    "wrong cardinality"
  requireThat ((before.sessionsContaining row.id).size == 2) "missing link"

  c.setPaneTitle target "wide"
  requireThat ((← c.clientCount) == launches + 2)
    "expected one probe and one title change"
  let after ← c.snapshot
  requireThat ((after.sessionsContaining row.id).size == 2) "lost link"
  requireThat (selected.first?.map (·.title) == some row.title &&
    row.title != "wide")
    "old observation changed"
  requireThat ((after.findPane? row.id).map (·.title) == some "wide")
    "title missing"

  c.killPane target
  match ← (c.setPaneTitle target "gone").toBaseIO with
  | .error (.stale _) => pure ()
  | .error e => throw e
  | .ok _ => throw (.invalid "removed target accepted")

/-- Checks that the owned socket disappears before reporting success. -/
def main : IO Unit := do
  let path ← TmuxIO.run <| withPrivateServer {
    initialSession := "dev", width := 180
    command := .program "/bin/cat" #["-u"]
  } fun c => do
    labelPane c
    return c.endpoint.path
  if ← path.pathExists then throw (IO.userError "owned socket survived")
  IO.println "3 appearances, 2 panes, 1 title change, stale target refused"
