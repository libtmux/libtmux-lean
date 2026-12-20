module

public import Tmux.Operations
public import Tmux.Layout
import all Tmux.Scope
import all Tmux.Support.Native

/-! Read the native layout and restore it only after reconciling pane identities.
A live check cannot exclude a later change made by another tmux client. -/

public section
namespace Tmux.Connection
open Internal

/-- Read exactly one active pane's stored layout and require a matching parent and wire version. -/
private def readLayout (c : Connection) (w : WindowRef) (b : Budget) : TmuxIO Layout := do
  checkRef c w
  let schema := Format.windowLayout
  let args := #["list-panes", "-t", w.id.render, "-f", "#{pane_active}", "-F", schema.render]
  let bytes ← execute c b #[args] false (some w.id.render)
  let #[(id, source)] ← TmuxIO.ofExcept (schema.decode bytes { bytes := b.stdoutLimit })
    | throw (.protocol "expected exactly one active pane for window layout")
  unless id == w.id do throw (.stale w.id.render)
  let layout ← TmuxIO.ofExcept (Native.layoutSource c.daemon.version source)
  let expected := if c.supports .jsonLayout then LayoutEncoding.json else .legacy
  unless layout.encoding == expected do throw (.protocol "unexpected subprocess layout encoding")
  return layout

/-- Read one window's unzoomed layout on the subprocess transport. -/
def windowLayout (c : Connection) (window : WindowRef) (options : RequestOptions := {}) :
    TmuxIO Layout := do
  readLayout c window (← budget options)

end Tmux.Connection

namespace Tmux.Internal

/--
Compare assignments by native index in version 2 and by traversal order in the legacy format.
-/
def identityOrder (l : Layout) : Array (PaneId × Nat) :=
  let entries := l.panes.map fun p =>
    match p.metadata with
    | .legacy => (p.id, 0)
    | .json index .. => (p.id, index)
  if l.encoding == .legacy then entries else entries.qsort (·.2 < ·.2)

/-- Check version and encoding eligibility of a desired layout before reading current state. -/
def validateApplyDesired (version : Version) (desired : Layout) : Except Error Unit := do
  version.qualify
  if desired.encoding == .json then version.require .jsonLayout
  if desired.encoding == .legacy && !desired.floating.isEmpty then
    throw (.unsupported "restore legacy floating layout" (toString version))

/-- Verify the live window population and encoding match the desired layout before restoring. -/
def validateApplyCurrent (version : Version) (window : WindowId)
    (current desired : Layout) : Except Error Unit := do
  if current.encoding != desired.encoding then
    throw (.invalid "expected the daemon's native layout encoding")
  if current.encoding == .legacy && !current.floating.isEmpty then
    throw (.unsupported "restore over legacy floating panes" (toString version))
  unless identityOrder current == identityOrder desired do
    throw (.stale s!"pane assignment for {window}")

end Tmux.Internal

namespace Tmux.Connection
open Internal

/-- Apply a validated layout to the same window population. tmux assigns leaves by
position or index and can ignore the embedded ID. Require a fresh match first. Legacy
floating layouts cannot be restored reliably and are observation-only. -/
def applyLayout (c : Connection) (window : WindowRef) (desired : Layout)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c window
  let version := c.daemon.version
  TmuxIO.ofExcept (validateApplyDesired version desired)
  let current ← readLayout c window b
  TmuxIO.ofExcept (validateApplyCurrent version window.id current desired)
  let _ ← execute c b #[#["select-layout", "-t", window.id.render, desired.source]] true
    (some window.id.render)

/-- Parse layout text and apply it via {name}`Connection.applyLayout`. -/
def applyLayoutSource (c : Connection) (window : WindowRef) (source : String)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let desired ← TmuxIO.ofExcept (Native.layoutSource c.daemon.version source)
  c.applyLayout window desired options

/-- Create a floating pane from 3.7. Requesting modal focus requires 3.8. -/
def newFloatingPane (c : Connection) (target : PaneRef) (program := Program.default)
    (modal := false) (options : RequestOptions := {}) : TmuxIO PaneRef := do
  let b ← budget options
  checkRef c target
  let cmd ← TmuxIO.ofExcept (Command.floating target.id modal program)
  submitRef c b cmd (some target.id.render)

/-- Read modal status on 3.8 or later, independent of focus and copy mode. -/
def isModal (c : Connection) (target : PaneRef) (options : RequestOptions := {}) :
    TmuxIO Bool := do
  let b ← budget options
  checkRef c target
  let schema := Format.paneModal
  TmuxIO.ofExcept (schema.validate c.daemon.version)
  let filter := "#{==:#{pane_id}," ++ target.id.render ++ "}"
  let args := #["list-panes", "-t", target.id.render, "-f", filter, "-F", schema.render]
  let bytes ← execute c b #[args] false (some target.id.render)
  let #[(id, flag)] ← TmuxIO.ofExcept (schema.decode bytes { bytes := b.stdoutLimit })
    | throw (.stale target.id.render)
  unless id == target.id do throw (.stale target.id.render)
  return flag

end Tmux.Connection
