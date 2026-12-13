module

public import Tmux.Query
public import Tmux.Internal.Engine

/-! Explicit acquisition, target resolution and the first structural operations. -/

public section
namespace Tmux.Connection
open Internal

private def listing (c : Connection) (b : Budget) {k : Format.Source}
    (schema : Format.Schema k α) : TmuxIO (Array α) := do
  let bytes ← execute c b #[schema.command] false
  let rows ← TmuxIO.ofExcept (schema.decode bytes { bytes := b.stdoutLimit })
  b.check "listing" .response
  return rows

/-- Fetch a reviewed metadata projection. The result alone cannot issue commands. -/
def project (c : Connection) {k : Format.Source} (schema : Format.Schema k α)
    (options : RequestOptions := {}) : TmuxIO (Array α) := do
  listing c (← budget options) schema

private def acquire (c : Connection) (b : Budget) : TmuxIO Snapshot := do
  let start ← IO.monoMsNow
  let sessions ← listing c b Format.sessions
  let windows ← listing c b Format.windows
  let panes ← listing c b Format.panes
  let clients ← listing c b Format.clients
  let graph ← TmuxIO.ofExcept (Snapshot.ofListings ⟨sessions, windows, panes, clients⟩)
  b.check "snapshot" .response
  return observed c graph start (← IO.monoMsNow)

private def complete (c : Connection) (b : Budget) : TmuxIO Snapshot := do
  try acquire c b catch e =>
    match e with
    | .observation _ => acquire c b
    | _ => throw e

/-- Acquire sessions, placements, panes and clients. Retry one conflicting graph within the
original deadline. A successful snapshot can span several different instants. -/
def snapshot (c : Connection) (options : RequestOptions := {}) : TmuxIO Snapshot := do
  complete c (← budget options)

/-- Check the request before any client launch. Keep the freshly acquired graph with the rows. -/
def fetch (c : Connection) (request : Query α) (options : RequestOptions := {}) :
    TmuxIO (Selection α) := do
  let b ← budget options
  TmuxIO.ofExcept request.validate
  let rows := request.evaluate (← complete c b)
  b.check "query" .response
  return rows

/-- Create a detached session and retain its returned identity. -/
def createSession (c : Connection) (opts : SessionOptions) (options : RequestOptions := {}) :
    TmuxIO SessionRef := do
  let b ← budget options
  let cmd ← TmuxIO.ofExcept (Command.newSession opts)
  return issued c (← submit c b cmd)

/-- Link a physical window into an unused session slot without selecting it. -/
def linkWindow (c : Connection) (window : WindowRef) (session : SessionRef) (index : Nat)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c window
  checkRef c session
  let _ ← execute c b #[#["link-window", "-d", "-s", window.id.render,
    "-t", s!"{session.id}:{index}"]] true (some window.id.render)

/-- Set a literal title once. Refuse an empty title on 3.7 and backslashes from 3.7
because those daemons cannot preserve them. A fresh snapshot verifies the result. -/
def setPaneTitle (c : Connection) (pane : PaneRef) (title : String)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c pane
  let v := c.daemon.version
  if (v == .stable 7 && title.isEmpty) || (v.atLeast (.stable 7) && title.contains '\\') then
    throw (.unsupported "literal title" (toString v))
  submit c b (← TmuxIO.ofExcept (Command.setPaneTitle pane.id title)) (some pane.id.render)

/-- Remove a pane from its window, including every linked appearance. -/
def killPane (c : Connection) (pane : PaneRef) (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c pane
  let _ ← execute c b #[#["kill-pane", "-t", pane.id.render]] true (some pane.id.render)

end Tmux.Connection

namespace Tmux

/-- Run a reusable request against a connection. Each invocation reads a new snapshot. -/
def Query.fetch (query : Query α) (c : Connection) (options : RequestOptions := {}) :
    TmuxIO (Selection α) := c.fetch query options

end Tmux
