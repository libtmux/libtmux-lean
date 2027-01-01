# tmux CLI to Lean API cheat sheet

Quick lookup from tmux commands to typed `libtmux` Lean 4 APIs. Live calls run
under an explicit [`Connection`](../Tmux/Scope.lean) or an attached
[`Control`](../Tmux/Control.lean) client (which runs commands without spawning
a subprocess per call).

## Connect or start a server

| Task | Lean API |
| --- | --- |
| Start an isolated private server | `withPrivateServer { directory := some dir, command := ... } fun c => ...` |
| Borrow an explicit Unix socket | `withConnection { endpoint := ⟨path⟩ } fun c => ...` |
| Borrow the enclosing `$TMUX` server (opt-in) | `withCurrentServer fun c => ...` |
| Borrow tmux's default socket (opt-in) | `withDefaultServer fun c => ...` |
| Parse `$TMUX` without connecting | `Endpoint.parseTmuxEnv` / `Endpoint.fromEnv?` |
| Compute default socket path | `Endpoint.default?` |

## Sessions, windows and panes

| tmux command | Lean API |
| --- | --- |
| `new-session -d -c dir` | `c.createSession { name := "ws", directory := some dir }` → `CreatedSession` (`.session`, `.window`, `.pane`) |
| Ensure session exists | `c.ensureSession { name := "ws", directory := some dir }` → `Ensured CreatedSession` (`.created` / `.reused`) |
| `has-session` (exact) | `c.hasSession "name"` (queries `list-sessions` for exact name matching) |
| `rename-session` / `kill-session` | `c.renameSession`, `c.killSession` |
| `new-window -d -c dir` | `c.newWindow session { name := some "ed", directory := some dir }` → `CreatedWindow` (`.window`, `.pane`) |
| Ensure window exists | `c.ensureWindow session "ed" { directory := some dir }` → `Ensured CreatedWindow` (`.created` / `.reused`) |
| `rename-window` / `select-window` / `kill-window` | `c.renameWindow`, `c.selectWindow`, `c.killWindow` |
| `link-window` / `unlink-window` | `c.linkWindow`, `c.unlinkWindow` |
| `split-window -h -c dir -l 40%` | `c.splitPane pane { placement := .right, size := .percent (Percent.ofNat 40), directory := some dir }` |
| `select-pane -T title` | `c.setPaneTitle pane "title"` |
| `select-pane` / `resize-pane` / `swap-pane` / `kill-pane` | `c.selectPane`, `c.resizePane`, `c.swapPane`, `c.killPane` |
| `break-pane` / `join-pane` / `respawn-pane` | `c.breakPane`, `c.movePane`, `c.respawnPane` |
| Run a program and read its exit status (tmux 3.7 or newer) | `c.runProgram session #["make", "test"] (request := { timeout := 60000 })` → `OwnedProgram.Result` (`.exit`, `.output`), or `Error.deadline` after the timeout, which defaults to five seconds; `c.startProgram`, `c.withProgram`; `c.runProgramReport` and `c.withProgramReport` keep the result when the pane could not be removed |
| `send-keys -l` / `send-keys` | `c.sendText`, `c.sendKeys` |
| `capture-pane -p` | `c.captureBytes`, `c.captureText`, `c.waitForText` |
| `clear-history` | `c.clearHistory pane` |
| `select-layout` | `c.selectLayout window .tiled`, `c.windowLayout`, `c.applyLayout` |
| `display-popup` | `c.displayPopup { client := some tty, title := some "pop", command := .shell "true" }` |

Over [`Control`](../Tmux/Control.lean), `displayPopup` requires `client` or
`closeExisting` because tmux ignores popups on `CLIENT_CONTROL` clients.

## Options, hooks, buffers and environment

| tmux command | Lean API |
| --- | --- |
| `set-option -g mouse on` | `c.setOption .globalSession .mouse true` |
| `show-options -qv` | `c.getOption .globalSession .mouse` → `Option Bool` |
| `set-option -u` | `c.unsetOption .globalSession .mouse` |
| `set-option -g @tag val` | `c.setOption .globalSession (.user "tag") "val"` |
| `set-hook` / `show-hooks` / `set-hook -u` | `c.setHook`, `c.getHooks`, `c.unsetHook`, `c.invokeHook` |
| `set-buffer` / `paste-buffer` / `delete-buffer` | `c.setBuffer`, `c.pasteBuffer`, `c.renameBuffer`, `c.deleteBuffer`, `c.pasteText` |
| `load-buffer` / `save-buffer` | `c.loadBuffer`, `c.saveBuffer` |
| `set-environment` / `show-environment` | `c.setEnvironment`, `c.showEnvironment`, `c.unsetEnvironment` |

## Queries and shared transport

| Task | Lean API |
| --- | --- |
| Full consistent graph | `c.snapshot` |
| Single-table projection | `c.project schema` |
| Full query with provenance | `(Query.panes (PanePred.active.and (PanePred.widthAtLeast 100))).fetch c` |
| Narrow query (one listing when relation-free) | `q.fetchRows c` / `c.queryRows q` |
| Encode/decode v1 JSON queries | `q.encode`, `Query.decodePanes`, `Query.decodeSessions`, `Query.decodeWindows`, `Query.decodeClients` |
| Run a `Command α` on `Connection` or `Control` | `TmuxClient.run client cmd` |
| Typed control notifications | `Control.Notification` (`.sessionChanged`, `.windowAdd`, `.windowRenamed`, `.layoutChange`, `.unknown`) |
| Dependent multi-step plan | `Plan` with `plan.run c` or `client.runPlan plan` |
| Reviewed raw commands | `c.raw #["list-sessions"]`, `c.rawGroup #[...]`, `c.rawUnchecked #[...]` |

## Workspace example

Run this self-contained program on tmux 3.3a or newer. It creates and reuses a
session and window, sets typed options, runs a grouped raw command, queries by
title with one listing, and updates the title over both `Connection` and
`Control` through [`TmuxClient`](../Tmux/Client.lean).

<!-- example Examples/Workspace.lean -->
```lean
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
```
<!-- example Examples/Workspace.expected -->
```text
session: created -> reused
window: created -> reused
mouse: true
remain: failed
narrow: 1
control: via-control
```

## Notes

- Wrap `main` in `TmuxIO.run <| withCurrentServer fun c => do ...` to borrow
  your enclosing tmux server. `IO` calls such as `IO.println` lift into
  `TmuxIO` without `TmuxIO.ofIO`.
- Pass `directory := some "/path/to/repo"` to `createSession`, `newWindow`, and
  `splitPane`. Use `created.pane` from `CreatedSession` / `CreatedWindow`
  without taking an extra snapshot.
- Inside `c.withControl session { delivery := .events } fun ctrl => ...`,
  `ctrl.snapshot`, `ctrl.setPaneTitle`, `ctrl.setOption`, and `ctrl.captureText`
  avoid spawning subprocesses.

See [Architecture](architecture.md), [Queries](queries.md),
[Commands](commands.md), [Control](control.md) and
[Compatibility](compatibility.md) for semantics and version boundaries.
