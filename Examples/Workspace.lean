import Tmux
import Tmux.Control

/-! Run idempotent workspace setup, typed options, narrow queries, grouped raw
commands and a shared client helper on a private server. -/

open Tmux

/-- Render an {name}`Connection.EnsureStatus` value cleanly for display. -/
private def statusLabel : Connection.EnsureStatus → String
  | .created => "created"
  | .reused => "reused"

/-- Render a {name}`RemainOnExit` value cleanly for display. -/
private def remainLabel : Option RemainOnExit → String
  | some .off => "off"
  | some .on => "on"
  | some .failed => "failed"
  | some .key => "key"
  | some .failedKey => "failed-key"
  | none => "none"

/-- Set a pane title through any {name}`TmuxClient` transport. -/
private def labelPane {τ : Type} {out : Type → Type} [TmuxClient τ out]
    (client : τ) (pane : PaneRef) (title : String) : TmuxIO (out Unit) := do
  let cmd ← TmuxIO.ofExcept (Command.setPaneTitle pane.id title)
  TmuxClient.run client cmd

/-- Exercise lifecycle, option, query and transport helpers on one server. -/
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
          let found := (snap.panes.filter (·.title == "via-control")).first?
          pure ((found.map (·.title)).getD "missing")
      else
        pure "unsupported (tmux < 3.3a)"
    IO.println s!"session: {statusLabel s1.status} -> {statusLabel s2.status}"
    IO.println s!"window: {statusLabel w1.status} -> {statusLabel w2.status}"
    IO.println s!"mouse: {mouse.map toString |>.getD "none"}"
    IO.println s!"remain: {remainLabel remain}"
    IO.println s!"narrow: {panes.size}"
    IO.println s!"control: {ctrlTitle}"
