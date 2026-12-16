# Split a pane and send input

Run [the split example](../Examples/Commands.lean) in a built checkout
with stable tmux 3.3a or later. The script selects a private socket and
an explicit executable. The example owns the daemon.

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Commands.lean
```

[`Plan.run`](../Tmux/Plan.lean) creates a right pane with `-l 40%` and
sends `-status;` as one literal argument. Enter is a separate step. The
program waits for both the terminal echo and the line from `cat`.

[`Connection.applyTo`](../Tmux/Plan.lean) runs a title change on each
pane in the next snapshot. Check each result before counting successes.
The last read verifies both titles.

<!-- example Examples/Commands.lean -->
```lean
import Tmux

/-! Send input after a split, then label both panes in a batch. -/

open Tmux

/-- Keep the new pane ID if a later step fails. -/
private def send (c : Connection) : TmuxIO PaneId := do
  let start ← c.onePaneRef (← c.snapshot).panes
  let split : SplitOptions := {
    placement := .right
    size := .percent (Percent.ofNat 40)
    command := .program "/bin/cat" #["-u"]
  }
  let plan : Plan := ⟨start, #[.split split, .text "-status;", .keys #[.enter]]⟩
  let report ← plan.run c
  if let some e := report.failure? then
    if report.current.id != start.id then
      TmuxIO.ofIO (IO.eprintln s!"Created {report.current.id} before failure")
    throw e
  let _ ← c.waitForText report.current "-status;\n-status;"
  return report.current.id

/-- Check each attempted target and read the two titles back from tmux. -/
private def labelBoth (c : Connection) : TmuxIO Nat := do
  let rows := (← c.snapshot).panes
  let reports ← c.applyTo rows #[.title "ready"]
  for report in reports do
    if let some e := report.failure? then throw e
  let after ← c.snapshot
  unless reports.size == 2 && after.panes.size == 2 &&
      after.panes.all (·.title == "ready") do
    throw (.protocol "expected two labeled panes")
  return reports.size

/-- Report the echoed input and batch size after the server stops. -/
def main : IO Unit := do
  let (pane, count) ← TmuxIO.run <| withPrivateServer {
    width := 180, command := .program "/bin/cat" #["-u"]
  } fun c => do
    let pane ← send c
    return (pane, ← labelBoth c)
  IO.println s!"Echo observed in {pane}"
  IO.println s!"Labeled {count} panes"
```

After teardown, the program prints the new pane ID and the number of
panes labeled by the batch.

<!-- example Examples/Commands.expected -->
```text
Echo observed in %1
Labeled 2 panes
```

For sizes read at runtime, use [`Percent.checked`](../Tmux/Command.lean)
or [`Cells.checked`](../Tmux/Command.lean). tmux decides whether a valid
size fits.

`Program.shell` runs
explicit shell source. `Program.program` passes an executable and arguments
directly. Supply at least one argument because tmux interprets a lone word as
shell source. `Program.default` uses the server's default.

## Keep the successful part

For just the split and the text,
[`Connection.splitAndSend`](../Tmux/Plan.lean) returns a new reference and
a separate input result.
If the split succeeds but the send fails, keep the returned ID. Reobserve
the same generation before deciding whether to send more input. Retrying
the split can create another pane.

[`Plan.run`](../Tmux/Plan.lean) validates every step first. A split changes the
target for later steps. Inspect [`PlanReport.current`](../Tmux/Plan.lean)
and [`PlanReport.results`](../Tmux/Plan.lean) even when
[`PlanReport.failure?`](../Tmux/Plan.lean) returns an error.

[`Connection.applyTo`](../Tmux/Plan.lean) freezes each selected ID once.
It preserves repeated intentional steps. By default the first failed target
ends a batch. Use [`OnFailure.continueBatch`](../Tmux/Plan.lean) for
independent targets. If the batch stops early, only attempted targets
have reports.

Plans on one connection run in sequence. Other clients and standalone
operations can interleave. No grouping rolls back earlier changes.
A timeout or cancellation after dispatch leaves an uncertain outcome.
`withPrivateServerReport` and `pasteTextReport` keep the body result and
any cleanup problems separately.

## Choose a session or window name

To name a window when you create it, pass `{ name := some "build-#S" }`
to [`Connection.newWindow`](../Tmux/Operations.lean). Omit
[`WindowOptions.name`](../Tmux/Command.lean) to let tmux choose the name.

The name `"build-#S"` keeps the two characters `#S`. The same rule applies
to `createSession`, `renameSession` and `renameWindow`. Use
[`raw`](../Tmux/Operations.lean) only if you intend tmux to expand a
FORMAT expression.

Native naming rules still apply. Older servers replace periods and colons in
session names with underscores. Some operations double backslashes in the
stored name. See the [version checks](compatibility.md) for tmux 3.7. Keep
the returned ID and read a new snapshot to see the server's spelling.

## Choose the scope

- [`linkRef`](../Tmux/Operations.lean) binds a session, slot and expected
  window. `unlinkWindow` and `moveWindow` check all three before acting.
  If window `7-edit` moves from slot 7 to 12, the old reference returns
  `Error.stale` even though tmux can still match `7` by name. Take a fresh
  snapshot and resolve the new link. `killWindow` removes every link to
  the window.
- When `movePane`, `moveWindow` or `linkWindow` fails, `Error.stale` identifies
  the missing source or destination. If tmux cannot identify either one, inspect
  the [command failure](../Tmux/Error.lean) and acquire a new snapshot.
- [`getOption`](../Tmux/Options.lean) returns `none` for a missing local value.
  Set `inheritValue` to include inherited values. An explicitly empty option is
  `some ""`.
- `getHooks` distinguishes an absent override from an empty local array.
  Preserve the indices in each `HookEntry`. `.append` may fill a gap.
  `setHook` accepts trusted tmux program text.
- [`setBuffer`](../Tmux/Buffers.lean) and `pasteText` reject empty text before
  starting a client. tmux can accept an empty write and leave the previous text
  in place. To remove that text on tmux 3.4 or newer, call `deleteBuffer` with
  the exact name. Skip the paste when there is nothing to send.
- On tmux 3.7 and later, choose a destination name without backslashes for
  `setBuffer` and [`renameBuffer`](../Tmux/Buffers.lean). tmux doubles each
  backslash when it stores a name, which can overwrite another buffer. These
  calls return `Error.unsupported` before starting a client. Use the exact
  name from `list-buffers` when reading, renaming or deleting an existing buffer.
- [`pasteBuffer`](../Tmux/Buffers.lean) can delete an explicitly named buffer
  after a successful paste on 3.3a. `pasteText` requires 3.4 to clean up a
  temporary buffer even after an aborted paste.

## Interpret the output

[`captureBytes`](../Tmux/Capture.lean) returns tmux's printed grid with line
endings. By default it reads the visible screen. `captureText` checks UTF-8.
`waitForText` polls with `-J` to join soft wraps, checks the pane before and
after each capture and uses one deadline. A match describes the screen only. It
cannot prove that a command completed.

Global and local hooks can print additional data. The capture and scalar
readers check the hook arrays and an identity witness in one command
queue. Configured hooks still run. Ambiguous output raises a protocol
error. The library assumes the built-in commands keep their native names.

`processField` reads a process path or command once. It refuses the
3.4, 3.5 and 3.5a printers that can change bytes. `processFields` uses tmux
argument escaping from 3.7. Process fields stay outside the counted core
schema because a second lookup may differ.

`raw` and `rawBatch` accept reviewed literal commands and flags (including
`display-popup`). Use one array per command. The client escapes trailing
separators, resolves native aliases and refuses ambiguous commands or
unsupported features before the batch starts. Supply explicit targets. When a
native flag or subcommand is not in the allowlist,
[`rawUnchecked`](../Tmux/Operations.lean) bypasses review while preserving
socket pinning, server identity checks, bounded I/O and cancellation. Typed
helpers cover pane and window resizing, swapping, respawning, window rotation
and selection, environment variables, `pipe-pane`, history clearing, copy mode,
key bindings, buffer files, client switching and synchronization channels
(`waitForChannel`/`signalChannel`), alongside open `Key`, `Hook`, `OptionKey`
and counted `Format` schemas. Embedded FORMAT expressions, hook programs and
shell source can run code. Treat them as trusted input. `NativeOutput` includes
all client output, including hook output.

See [the generated manifest](../capabilities.json) for the applicable
stable releases. It describes the behavior required of the daemon. The
client binary can have a different version. See
[the compatibility guide](compatibility.md) for how the client checks the daemon
before dispatch.
