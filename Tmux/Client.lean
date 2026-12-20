module

public import Tmux.Options
public import Tmux.Buffers
public import Tmux.Plan
public import Tmux.WindowLayout

/-! Shared transport interface unifying subprocess {name}`Tmux.Connection` and managed
{lit}`Control` attachments over typed {name}`Tmux.Command` values, projections, captures and
raw commands. -/

public section
namespace Tmux

/-- Common operations implemented by both {name}`Connection` (returning bare values via
{name}`_root_.Id`) and control-mode attachments (returning guarded receipts). -/
class TmuxClient (τ : Type) (out : outParam (Type → Type)) where
  /-- Execute one typed {name}`Command` directly on this client. -/
  run (c : τ) {α : Type} (cmd : Command α) (options : RequestOptions := {}) :
    TmuxIO (out α)
  /-- Acquire a full immutable server {name}`Snapshot`. -/
  snapshot (c : τ) (options : RequestOptions := {}) : TmuxIO Snapshot
  /-- Read a typed metadata projection in native listing order. -/
  project (c : τ) {k : Format.Source} {α : Type} (schema : Format.Schema k α)
      (options : RequestOptions := {}) : TmuxIO (out (Array α))
  /-- Read raw grid bytes from one pane. -/
  captureBytes (c : τ) (pane : PaneRef) (opts : CaptureOptions := {})
      (options : RequestOptions := {}) : TmuxIO (out ByteArray)
  /-- Read UTF-8 screen text from one pane. -/
  captureText (c : τ) (pane : PaneRef) (opts : CaptureOptions := {})
      (options : RequestOptions := {}) : TmuxIO (out String)
  /-- Submit one reviewed native argv item. -/
  raw (c : τ) (words : Array String) (options : RequestOptions := {}) :
    TmuxIO (out NativeOutput)
  /-- Submit one unreviewed native argv item after basic validation. -/
  rawUnchecked (c : τ) (words : Array String) (options : RequestOptions := {}) :
    TmuxIO (out NativeOutput)

/-- Subprocess {name}`Connection` satisfies {name}`TmuxClient` with bare results. -/
instance : TmuxClient Connection _root_.Id where
  run c {_} cmd options := c.run cmd options
  snapshot c options := c.snapshot options
  project c {_ _} schema options := c.project schema options
  captureBytes c pane opts options := c.captureBytes pane opts options
  captureText c pane opts options := c.captureText pane opts options
  raw c words options := c.raw words options
  rawUnchecked c words options := c.rawUnchecked words options

end Tmux
