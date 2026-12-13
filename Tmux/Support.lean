module

public import Tmux.Support.Versions

/-! Eligibility for a connected daemon. The executable's release only qualifies a starter. -/

public section
namespace Tmux

/-- Optional features with a tested stable release boundary. -/
inductive Capability where
  /-- A persistent session attachment with guarded replies. -/
  | control
  /-- Stop and restart the delivery of pane output to this client. -/
  | controlPaneOff
  /-- Exact named buffer deletion. -/
  | deleteNamed
  /-- Exact named buffer rename. -/
  | renameBuffer
  /-- Safe native rejection of a layout without a checksum. -/
  | rejectMissingChecksum
  /-- Apply a version 2 JSON layout. -/
  | jsonLayout
  /-- Mirrored main layouts. -/
  | mirroredLayout
  /-- Omit unused cells in a capture. -/
  | trimCapture
  /-- Include line flags in a capture. -/
  | lineFlags
  /-- Format rows of key bindings. -/
  | keyFormat
  /-- Set a border style on a single pane. -/
  | paneBorder
deriving Repr, DecidableEq

namespace Internal

/-- Exact release exceptions for native command behavior. -/
inductive Defect where
  /-- Job output goes to a pane. -/
  | jobOutput
  /-- Break loses the requested name or fails. -/
  | breakName
  /-- The old percent flag reads a different argument. -/
  | splitPercent
  /-- Names with separators are rejected. -/
  | separators
deriving Repr, DecidableEq

/-- Human and machine identifiers used by both enforcement and the claim exporter. -/
structure Claim where
  /-- Shared capability identifier. -/
  id : String
  /-- Heading in the reference. -/
  name : String
  /-- Behavior at the public boundary. -/
  summary : String
  /-- Public entry points. -/
  apis : List String
  /-- Commands and relevant flags. -/
  commands : List (String × List String)

/-- First supported stable release and the behavior it gates. -/
def capability : Capability → Version × Claim
  | .control => (.stable 7, ⟨"control-mode", "Control mode",
      "Attach a managed control client to one session.",
      ["Tmux.Connection.withControl", "Tmux.Connection.withControlReport"],
      [("attach-session", [])]⟩)
  | .controlPaneOff => (.stable 7, ⟨"control-pane-off", "Suppress pane output",
      "Turn off pane output for a control client.",
      ["Tmux.Control.setOutput"], [("refresh-client", ["-A"])]⟩)
  | .deleteNamed => (.stable 4, ⟨"buffer-delete-named", "Delete a named buffer",
      "Delete a buffer without falling back to the top buffer.",
      ["Tmux.Connection.deleteBuffer", "Tmux.Connection.pasteText"], [("delete-buffer", ["-b"])]⟩)
  | .renameBuffer => (.stable 4, ⟨"buffer-rename", "Rename a buffer",
      "Rename an existing buffer by its exact name.",
      ["Tmux.Connection.renameBuffer"], [("set-buffer", ["-b", "-n"])]⟩)
  | .rejectMissingChecksum => (.stable 4,
      ⟨"layout-without-checksum", "Missing layout checksum",
        "Recognize a missing checksum as invalid without sending it to an unsafe parser.",
        ["Tmux.Connection.applyLayout"], [("select-layout", [])]⟩)
  | .jsonLayout => (.stable 8, ⟨"layout-json", "Version 2 layouts",
      "Restore a window from a validated JSON layout.",
      ["Tmux.Connection.applyLayout"], [("select-layout", [])]⟩)
  | .mirroredLayout => (.stable 5, ⟨"layout-mirrored-main", "Mirrored main layouts",
      "Place the main pane on the right or at the bottom.",
      ["Tmux.Connection.selectLayout"], [("select-layout", [])]⟩)
  | .trimCapture => (.stable 4, ⟨"capture-trim-blank-cells", "Trim unused cells",
      "End each captured row at its last used cell.",
      ["Tmux.Connection.captureBytes", "Tmux.Connection.captureText"], [("capture-pane", ["-T"])]⟩)
  | .lineFlags => (.stable 7, ⟨"capture-line-flags", "Capture line flags",
      "Prefix captured rows with their native line flags.",
      ["Tmux.Connection.captureBytes", "Tmux.Connection.captureText"], [("capture-pane", ["-F"])]⟩)
  | .keyFormat => (.stable 7, ⟨"list-keys-format", "Format key bindings",
      "Read the name of each key in a binding table.",
      ["Tmux.Connection.listKeys"], [("list-keys", ["-F"])]⟩)
  | .paneBorder => (.stable 7, ⟨"pane-border-style-per-pane", "Per-pane borders",
      "Override a border style on one pane.",
      ["Tmux.Connection.setOption"], [("set-option", ["-p"])]⟩)

/-- Exact affected releases and the action refused there. -/
def workaround : Defect → List Version × Claim
  | .jobOutput => ([Version.minimum, .stable 4],
      ⟨"run-shell-output-in-copy-mode", "Job output",
        "Refuse to promise job output when tmux sends it to a pane.",
        ["Tmux.Connection.runJob"], [("run-shell", [])]⟩)
  | .breakName => ([.stable 7],
      ⟨"break-pane-misnames-windows", "Break a pane into a window",
        "Refuse to move the pane when tmux can lose the new window name.",
        ["Tmux.Connection.breakPane"], [("break-pane", [])]⟩)
  | .splitPercent => ([.stable 4],
      ⟨"split-window-percent-size", "Literal percentage flag",
        "Refuse the native percentage flag that reads the wrong value.",
        ["Tmux.Connection.raw"], [("split-window", ["-p"])]⟩)
  | .separators => ([.stable 7],
      ⟨"name-separators-rejected", "Names containing separators",
        "Refuse session and window names with a colon or period on this release.",
        ["Tmux.Connection.createSession", "Tmux.Connection.newWindow",
         "Tmux.Connection.renameSession", "Tmux.Connection.renameWindow"],
        [("new-session", ["-n", "-s"]), ("new-window", ["-n"]),
         ("rename-window", []), ("rename-session", [])]⟩)

/-- A modal pane and its FORMAT flag first appear together in tmux 3.8. -/
def requireModal (v : Version) : Except Error Unit := do
  unless v.atLeast (.stable 8) do throw (.unsupported "modal panes" (toString v))

/-- Disallow an operation on the exact releases where it misbehaves. -/
def avoid (v : Version) (defect : Defect) : Except Error Unit := do
  let (affected, entry) := workaround defect
  if affected.contains v then throw (.unsupported entry.id (toString v))

end Internal

/-- Earliest stable release qualified for a feature. -/
def Capability.since (cap : Capability) : Version := (Internal.capability cap).1

/-- Test eligibility including the stable daemon floor. -/
def Version.supports (v : Version) (cap : Capability) : Bool :=
  v.qualify.isOk && v.atLeast cap.since

/-- Refuse an unsupported feature before any staging, attachment or mutation. -/
def Version.require (v : Version) (cap : Capability) : Except Error Unit := do
  v.qualify
  unless v.supports cap do throw (.unsupported (Internal.capability cap).2.id (toString v))

end Tmux
