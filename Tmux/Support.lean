module

public import Tmux.Error

/-! Eligibility for a connected daemon. The executable's release only qualifies a starter. -/

public section
namespace Tmux

namespace Internal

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
  | .control => (.minimum, ⟨Capability.control.id, "Control mode",
      "Attach a managed control client to one session.",
      ["Tmux.Connection.withControl", "Tmux.Connection.withControlReport"],
      [("attach-session", [])]⟩)
  | .controlPaneOff => (.stable 7, ⟨Capability.controlPaneOff.id, "Suppress pane output",
      "Turn off pane output for a control client.",
      ["Tmux.Control.setOutput"], [("refresh-client", ["-A"])]⟩)
  | .deleteNamed => (.stable 4, ⟨Capability.deleteNamed.id, "Delete a named buffer",
      "Delete a buffer without falling back to the top buffer.",
      ["Tmux.Connection.deleteBuffer", "Tmux.Connection.pasteText"], [("delete-buffer", ["-b"])]⟩)
  | .renameBuffer => (.stable 4, ⟨Capability.renameBuffer.id, "Rename a buffer",
      "Rename an existing buffer by its exact name.",
      ["Tmux.Connection.renameBuffer"], [("set-buffer", ["-b", "-n"])]⟩)
  | .rejectMissingChecksum => (.stable 4,
      ⟨Capability.rejectMissingChecksum.id, "Missing layout checksum",
        "Recognize a missing checksum as invalid without sending it to an unsafe parser.",
        ["Tmux.Connection.applyLayout"], [("select-layout", [])]⟩)
  | .jsonLayout => (.stable 8, ⟨Capability.jsonLayout.id, "Version 2 layouts",
      "Restore a window from a validated JSON layout.",
      ["Tmux.Connection.applyLayout"], [("select-layout", [])]⟩)
  | .mirroredLayout => (.stable 5, ⟨Capability.mirroredLayout.id, "Mirrored main layouts",
      "Place the main pane on the right or at the bottom.",
      ["Tmux.Connection.selectLayout"], [("select-layout", [])]⟩)
  | .trimCapture => (.stable 4, ⟨Capability.trimCapture.id, "Trim unused cells",
      "End each captured row at its last used cell.",
      ["Tmux.Connection.captureBytes", "Tmux.Connection.captureText"], [("capture-pane", ["-T"])]⟩)
  | .lineFlags => (.stable 7, ⟨Capability.lineFlags.id, "Capture line flags",
      "Prefix captured rows with their native line flags.",
      ["Tmux.Connection.captureBytes", "Tmux.Connection.captureText"], [("capture-pane", ["-F"])]⟩)
  | .keyFormat => (.stable 7, ⟨Capability.keyFormat.id, "Format key bindings",
      "Read the name of each key in a binding table.",
      ["Tmux.Connection.listKeys"], [("list-keys", ["-F"])]⟩)
  | .paneBorder => (.stable 7, ⟨Capability.paneBorder.id, "Per-pane borders",
      "Override a border style on one pane.",
      ["Tmux.Connection.setOption"], [("set-option", ["-p"])]⟩)
  | .programArgv => (.stable 7, ⟨Capability.programArgv.id, "Literal program arguments",
      "Start a program in a pane from an argument vector that no shell reads.",
      ["Tmux.Connection.startProgram", "Tmux.Connection.withProgram",
       "Tmux.Connection.withProgramReport", "Tmux.Connection.runProgram",
       "Tmux.Connection.runProgramReport"],
      [("respawn-pane", ["-k"])]⟩)
  | .programOwned => (.stable 7, ⟨Capability.programOwned.id, "Owned program",
      "Run a program in a pane the call creates, report its exit and remove the pane.",
      ["Tmux.Connection.startProgram", "Tmux.Connection.withProgram",
       "Tmux.Connection.withProgramReport", "Tmux.Connection.runProgram",
       "Tmux.Connection.runProgramReport", "Tmux.OwnedProgram.poll", "Tmux.OwnedProgram.wait",
       "Tmux.OwnedProgram.collect", "Tmux.OwnedProgram.terminate", "Tmux.OwnedProgram.close"],
      [("new-window", ["-d"]), ("set-option", ["-p"]), ("respawn-pane", ["-k"]),
       ("display-message", ["-p"]), ("run-shell", ["-C"]), ("list-panes", ["-f"]),
       ("show-hooks", ["-g"]), ("capture-pane", ["-S"]), ("if-shell", ["-F"]),
       ("kill-pane", [])]⟩)

/-- Exact affected releases and the action refused there. -/
def workaround : Defect → List Version × Claim
  | .jobOutput => ([Version.minimum, .stable 4],
      ⟨Defect.jobOutput.id, "Job output",
        "Refuse to promise job output when tmux sends it to a pane.",
        ["Tmux.Connection.runJob"], [("run-shell", [])]⟩)
  | .breakName => ([.stable 7],
      ⟨Defect.breakName.id, "Break a pane into a window",
        "Refuse to move the pane when tmux can lose the new window name.",
        ["Tmux.Connection.breakPane"], [("break-pane", [])]⟩)
  | .splitPercent => ([.stable 4],
      ⟨Defect.splitPercent.id, "Literal percentage flag",
        "Refuse the native percentage flag that reads the wrong value.",
        ["Tmux.Connection.raw"], [("split-window", ["-p"])]⟩)
  | .separators => ([.stable 7],
      ⟨Defect.separators.id, "Names containing separators",
        "Refuse session and window names with a colon or period on this release.",
        ["Tmux.Connection.createSession", "Tmux.Connection.newWindow",
         "Tmux.Connection.renameSession", "Tmux.Connection.renameWindow"],
        [("new-session", ["-n", "-s"]), ("new-window", ["-n"]),
         ("rename-window", []), ("rename-session", [])]⟩)

/-- A modal pane and its FORMAT flag first appear together in tmux 3.8. -/
def requireModal (v : Version) : Except Error Unit := do
  unless v.atLeast (.stable 8) do throw (.unsupported (.native .modalPanes) v)

/-- Disallow an operation on the exact releases where it misbehaves. -/
def avoid (v : Version) (defect : Defect) : Except Error Unit := do
  let (affected, _) := workaround defect
  if affected.contains v then throw (.unsupported (.defect defect) v)

end Internal

namespace Version

/-- Refuse development snapshots, prereleases and pre-3.3a servers. -/
def qualify (v : Version) : Except Error Unit := do
  unless (v.release matches .stable _) && v.atLeast minimum do
    throw (.unsupportedVersion (toString v))

end Version

/-- Earliest stable release qualified for a feature. -/
def Capability.since (cap : Capability) : Version := (Internal.capability cap).1

/-- Test eligibility including the stable daemon floor. -/
def Version.supports (v : Version) (cap : Capability) : Bool :=
  v.qualify.isOk && v.atLeast cap.since

/-- Refuse an unsupported feature before any staging, attachment or mutation. -/
def Version.require (v : Version) (cap : Capability) : Except Error Unit := do
  v.qualify
  unless v.supports cap do throw (.unsupported (.capability cap) v)

end Tmux
