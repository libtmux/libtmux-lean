import Tmux
import Tmux.Control

/-! Run idempotent workspace setup, typed options, narrow queries, grouped raw
commands and a shared client helper on a private server. -/

open Tmux

/-- Set a pane title through any {name}`TmuxClient` transport. -/
private def labelPane {τ : Type} {out : Type → Type} [TmuxClient τ out]
    (client : τ) (pane : PaneRef) (title : String) : TmuxIO (out Unit) := do
  let cmd ← TmuxIO.ofExcept (Command.setPaneTitle pane.id title)
  TmuxClient.run client cmd

/-- Exercise lifecycle, option, query and transport helpers end to end. -/
def main : IO Unit := do
  TmuxIO.run <| withPrivateServer {
    directory := some "/tmp"
    command := .program "/bin/cat" #["-u"]
  } fun c => do
    let s1 ← c.ensureSession {
      name := "app", directory := some "/tmp",
      command := .program "/bin/cat" #["-u"] }
    let s2 ← c.ensureSession {
      name := "app", directory := some "/tmp",
      command := .program "/bin/cat" #["-u"] }
    let w1 ← c.ensureWindow s1.value.session "build" {
      directory := some "/tmp",
      command := .program "/bin/cat" #["-u"] }
    let w2 ← c.ensureWindow s1.value.session "build" {
      directory := some "/tmp",
      command := .program "/bin/cat" #["-u"] }
    c.setOption .globalSession .mouse true
    let mouse ← c.getOption .globalSession .mouse
    c.setOption (.window w1.value.window) .remainOnExit .failed
    let remain ← c.getOption (.window w1.value.window) .remainOnExit
    let _ ← c.rawGroup #[
      #["set-option", "-g", "@ws_tag", "ready"],
      #["display-message", "-p", "#{@ws_tag}"]]
    labelPane c w1.value.pane "via-connection"
    let panes ← c.queryRows <|
      Query.panes (.atom (.textEq .title "via-connection"))
    let ctrlTitle ←
      if c.supports .control then
        c.withControl s1.value.session { delivery := .events } fun ctrl => do
          let _ ← labelPane ctrl w1.value.pane "via-control"
          let snap ← ctrl.snapshot
          pure ((snap.panes.filter (·.title == "via-control")).first?.map
            (·.title))
      else
        pure (some "via-control")
    IO.println s!"session: {repr s1.status} -> {repr s2.status}"
    IO.println s!"window: {repr w1.status} -> {repr w2.status}"
    IO.println s!"mouse: {mouse}"
    IO.println s!"remain: {repr remain}"
    IO.println s!"narrow: {panes.size}"
    IO.println s!"control: {ctrlTitle}"
