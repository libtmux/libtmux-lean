# Save and restore a window

Run [the complete layout example](../Examples/Layout.lean) with a built
checkout and stable tmux 3.3a or later.

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Layout.lean
```

The example splits a private window horizontally, saves its layout and
changes to a vertical split. [`applyLayout`](../Tmux/WindowLayout.lean)
restores the saved layout. The program verifies a fresh read.

<!-- example Examples/Layout.lean -->
```lean
import Tmux

/-! Save and restore a tiled window on a private server. -/

open Tmux

/-- Checks that restoration recovers the original split direction. -/
private def restore (c : Connection) : TmuxIO Nat := do
  let graph ← c.snapshot
  let pane ← graph.panes.one
  let first ← c.paneRef graph pane.id
  let window ← c.windowRef graph pane.windowId
  let _ ← c.splitPane first {
    placement := .right
    command := .program "/bin/cat" #["-u"]
  }
  let saved ← c.windowLayout window
  c.selectLayout window .evenVertical
  c.applyLayout window saved
  let restored ← c.windowLayout window
  unless restored.source == saved.source do
    throw (.protocol "unexpected layout after restore")
  return restored.panes.size

/-- Prints the restored pane count after server cleanup. -/
def main : IO Unit := do
  let n ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } restore
  IO.println s!"Restored {n} panes"
```

After the server stops, expect the restored pane count.

<!-- example Examples/Layout.expected -->
```text
Restored 2 panes
```

## Read the geometry

[`Connection.windowLayout`](../Tmux/WindowLayout.lean) reads the stored
tree from one active pane. The result records the wire version and original
text. [`Layout.parse`](../Tmux/Layout.lean) also
works offline through `import Tmux.Pure`. It accepts up to 65,536 bytes, 32
levels and 256 leaves.

Coordinates count terminal cells from the upper left, starting at zero.
One column or row separates neighboring tiles. `Layout.tiles` excludes floating
panes. `Layout.floating` is ordered from the top of the stack down.

- tmux 3.3a through 3.7c print a checksum and a legacy tree. A 3.7 floating
  leaf appears again in the stacking list. The decoder requires agreement
  between these records and returns a single leaf in `Layout.panes`.
- tmux 3.8 and 3.8a print version 2 JSON for subprocess clients. A floating
  leaf carries its stacking position. A pane's index and recent focus are
  distinct from its ID. A [control client](control.md#read-a-negotiated-layout)
  can receive a different encoding.

`newFloatingPane` requires 3.7. Passing `modal := true` requires 3.8.
Read `isModal` separately. For a table of IDs and modal flags use
[`Format.paneModal`](../Tmux/Format.lean) with
[`Connection.project`](../Tmux/Connection.lean). It reads every pane
appearance, including repeated links. Earlier daemons yield
`Error.unsupported` before a client starts, including when a caller maps
the schema or combines it with another field.

Floating panes may overlap, and their coordinates can be negative.

## Handle changes between reads

`applyLayout` accepts a parsed `Layout` and a window reference (call
`applyLayoutSource` to validate saved text first). It validates the
encoding, then reads the target again. A changed set of pane IDs or a
different assignment to pane indices raises a stale-target error.

Other clients can change the window after the identity check. A timeout
after submission leaves the outcome uncertain. If the window still exists,
call [`Connection.windowLayout`](../Tmux/WindowLayout.lean) again and
inspect the current pane IDs before choosing another action.

Use the native subprocess encoding for restores. Legacy floating layouts
are read-only. `raw` accepts named layouts and directs custom layouts through
the validation path. Missing or invalid checksums never reach the parser
on tmux 3.3a. See
[the compatibility table](compatibility.md#check-each-operation) for the release
boundaries.
