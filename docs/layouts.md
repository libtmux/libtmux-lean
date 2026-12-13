# Save and restore a window

Run [the complete layout example](../Examples/Layout.lean) with a built
checkout and stable tmux 3.3a or later.

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Layout.lean
```

The example splits a private window horizontally, saves its layout and
changes to a vertical split. It restores the saved layout, checks a fresh
read and prints `Restored 2 panes` after the server stops.

## Read the geometry

`windowLayout` reads the stored tree from one active pane. The result records
the wire version and original text. `Layout.parse` also works offline through
`import Tmux.Pure`. It accepts up to 65,536 bytes, 32 levels and 256 leaves.

Coordinates count terminal cells from the upper left, starting at zero.
One column or row separates neighboring tiles. `Layout.tiles` excludes floating
panes. `Layout.floating` is ordered from the top of the stack down.

- tmux 3.3a through 3.7c print a checksum and a legacy tree. A 3.7 floating
  leaf appears again in the stacking list. The decoder requires agreement
  between these records and returns a single leaf in `Layout.panes`.
- tmux 3.8 and 3.8a print version 2 JSON for subprocess clients. A floating
  leaf carries its stacking position. A pane's index and recent focus are
  distinct from its ID. A control client can receive a different encoding.

`newFloatingPane` requires 3.7. Passing `modal := true` requires 3.8.
Read `isModal` separately. Earlier daemons report an unsupported operation.
Floating panes may overlap, and their coordinates can be negative.

## Handle changes between reads

`applyLayout` accepts saved text and a window reference. It validates the
encoding, then reads the target again. A changed set of pane IDs or a
different assignment to pane indices raises a stale-target error.

Use `windowLayout` again after a failure. Other clients can still change
the window after the identity check. A timeout after submission leaves
the outcome uncertain. Observe the window before choosing another action.

Use the native subprocess encoding for restores. Legacy floating layouts
are read-only. `raw` accepts named layouts and directs custom layouts through
the validation path. Missing or invalid checksums never reach the parser
on tmux 3.3a.
