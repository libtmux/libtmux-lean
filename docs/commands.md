# Split a pane and send input

Run [the split example](../Examples/Commands.lean) in a built checkout
with stable tmux 3.3a or later. The script selects a private socket and
an explicit executable. The example owns the daemon.

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Commands.lean
```

The example creates a right pane with `-l 40%`, sends `-status;` as one
literal argument and sends Enter separately. It waits for two lines from
the terminal and `cat`. After teardown it prints `Echo observed in %1`.

Use `Percent.checked` or `Cells.checked` for sizes read at runtime. tmux
decides whether a valid size fits. `Program.shell` runs explicit shell
source. `Program.program` passes an executable and arguments directly.
Supply at least one argument because tmux interprets a lone word as shell
source. `Program.default` uses the server's default.

## Keep the successful part

`splitAndSend` returns a new reference and a separate input result.
If the split succeeds but the send fails, keep the returned ID. Reobserve
the same generation before deciding whether to send more input. Retrying
the split can create another pane.

`Plan.run` validates every step first. A split changes the target for
later steps. Inspect `PlanReport.current` and `results` even when
`failure?` returns an error. `applyTo` freezes each selected ID once.
It preserves repeated intentional steps. By default the first failed
target ends a batch. Use `.continueBatch` for independent targets.

Plans on one connection run in sequence. Other clients and standalone
operations can interleave. No grouping rolls back earlier changes.
A timeout or cancellation after dispatch leaves an uncertain outcome.
`withPrivateServerReport` and `pasteTextReport` keep the body result and
any cleanup problems separately.

## Choose the scope

- `linkRef` binds a session, slot and expected window. `unlinkWindow`
  checks that slot again. `killWindow` removes every link to the window.
- `getOption` returns `none` for a missing local value. Set `inheritValue`
  to include inherited values. An explicitly empty option is `some ""`.
- `getHooks` distinguishes an absent override from an empty local array.
  Preserve the indices in each `HookEntry`. `.append` may fill a gap.
  `setHook` accepts trusted tmux program text.
- `pasteBuffer` can delete an explicitly named buffer after a successful
  paste on 3.3a. `pasteText` requires 3.4 to clean up a temporary buffer
  even after an aborted paste.

## Interpret the output

`captureBytes` returns tmux's printed grid with line endings. By default
it reads the visible screen. `captureText` checks UTF-8. `waitForText`
polls with `-J` to join soft wraps, checks the pane before and after
each capture and uses one deadline. A match describes the screen only.
It cannot prove that a command completed.

Global and local hooks can print additional data. The capture and scalar
readers check the hook arrays and an identity witness in one command
queue. Configured hooks still run. Ambiguous output raises a protocol
error. The library assumes the built-in commands keep their native names.

`processField` reads a process path or command once. It refuses the
3.4 and 3.5 printers that can change bytes. `processFields` uses tmux
argument escaping from 3.7. Process fields stay outside the counted core
schema because a second lookup may differ.

`raw` and `rawBatch` accept reviewed literal commands and flags. Use one
array per command. The client escapes trailing separators, resolves native
aliases and refuses ambiguous commands or unsupported features before the
batch starts. Supply explicit targets. Embedded FORMAT expressions, hook
programs and shell source can run code. Treat them as trusted input.
`NativeOutput` includes all client output, including hook output.

See [the generated manifest](../capabilities.json) for the applicable
stable releases. It describes the behavior required of the daemon. The
client binary can have a different version.
