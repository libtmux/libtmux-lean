# Choose a supported tmux operation

The [Lean package](../lakefile.toml) targets Unix (`Linux` and `macOS`) and
stable tmux **3.3a or newer**. A newer executable can reach an older daemon.
Check the [daemon's supported features](../Tmux/Support.lean) before selecting
a command. For the exact releases tested, see
[the matrix](#qualify-the-library).

## Check the daemon before dispatch

[`withPrivateServer`](../Tmux/Scope.lean) checks the executable's
`-V` reply before starting a foreground daemon on a private socket. The
library verifies that the server reports the PID of that child. Plain 3.3,
development builds and release candidates fail
[qualification](../Tmux/Support.lean).

To borrow a running daemon, supply an explicit socket to `withConnection`.
The library checks for a socket and hard-links it into a `0700` sibling pin
directory beside the socket (falling back to the scope directory, or direct
probing under `PinPolicy.fallbackDirect` when hard linking fails). A missing
path yields `Error.absent`, and a symlink always raises `Error.invalid`.
The borrower never starts a missing server.

The non-starting client uses a deliberately unknown command through
`run-shell -C`. The library checks a per-request marker, version, PID and
start time in the expected diagnostic. An ordinary `display-message` can
trigger [owner hooks][display]. Changing the probe command's native
meaning or adding extra output can invalidate the diagnostic.

Each subprocess operation rechecks the original address. On a known replacement,
discard old references and open a new scope. A swap after that check
cannot redirect a command sent through the private hard link. The
[replacement test](../scripts/Replacement.lean) uses two servers that both
have a pane named `%0` and checks the second server independently.
[Control clients](control.md) repeat qualification on each attachment and
send subsequent commands through that same connection to the daemon.

## Check each operation

[Native command checks](../Tmux/Support/Native.lean) cover reviewed aliases,
combined flags, literal calls and library builders. [Plans](commands.md)
check known steps before the first effect. Keep arbitrary shell source,
hook programs and owner-defined aliases under the caller's control.

| Operation | Behavior |
| --- | --- |
| Wait for pane text | Poll joined rows with `capture-pane -J`, check the pane is alive and reject ambiguous hook output. |
| Run a program and read its exit | Works from 3.3a. Set `remain-on-exit` on a new pane, start the argument vector with `respawn-pane -k` and poll `pane_dead_status` and `pane_dead_signal`. Before 3.7 a `pipe-pane` on the pane makes tmux look for unread output before it closes the terminal, which makes a missing end of output rarer. See [program runs](commands.md#run-a-program-and-read-its-exit-status). |
| Attach a control client | Require 3.3a, including on reconnect. Per-pane output suppression requires 3.7. See [ordered output and shutdown](control.md). |
| Delete or rename a named buffer | Require 3.4. A missing name can otherwise affect an unrelated top buffer. |
| Paste text | Require 3.4 for cleanup after a failed paste. Pasting an existing named buffer with deletion works on 3.3a. |
| Capture job stdout | Refuse `runJob` on 3.3a and 3.4 because job output can go to a pane. |
| Split by percentage | Use `-l 40%`. Refuse a literal `-p` on 3.4. |
| Break a pane | Refuse on 3.7 even without a name. The operation can lose the expected window name. |
| Create or rename sessions and windows | Reject a colon or period in names on 3.7. |
| Set a pane title | Reject control characters, an empty title on 3.7 and backslashes from 3.7. |
| Read or restore layouts | [Mirrored layouts](layouts.md) require 3.5, floating panes 3.7 and modal panes and JSON layouts 3.8. Legacy floating layouts are read-only. |

See the generated [capabilities and workarounds](../capabilities.json)
for the shared rules, their API names and refusal errors. The library also
checks input constraints, such as the [two-word minimum](../Tmux/Command.lean)
for direct program execution.

## Test the output boundary

A [FORMAT schema](../Tmux/Format.lean) pairs reviewed fields with typed
decoders. To read `#{n:pane_id}:#{pane_id},` the
[byte reader](../Tmux/Protocol.lean) consumes the decimal count, colon, exact
payload and comma. Only the end of the final field allows a record LF. The UTF-8
check happens after framing. A bad number, malformed flag or truncated field
raises `Error.decode` with the field and byte offset.

The printer can still change a value after counting it. On 3.4, 3.5 and
3.5a a carriage return between `x` and `y` can print as the two characters
`\r`. The length still says three. The decoder rejects the changed frame.
See the [printer][printer], the [upstream change][printer-fix] and the
[wire tests](../Tests/Wire.lean) for control bytes, Unicode and truncation.

The count and value evaluate a field twice. A process path or command can
change in between. [`processField`](../Tmux/Capture.lean) requests one value
with a pane ID witness, checks relevant hooks and refuses the three
transforming printers. From 3.7, `processFields` uses
[argument quoting][quoting] and a
[dedicated decoder](../Tmux/Protocol/Argument.lean) for bulk reads.

An `after-capture-pane` hook can print a marker to the same client as the
pane. The [capture tests](../Tests/Operations.lean) check that a hook alone
cannot satisfy a wait. The library leaves the owner's hooks intact.

## Qualify the library

[CI](../.github/workflows/ci.yml) gates Ubuntu 24.04 on Lean `4.37.1` without
tmux, runs live Ubuntu jobs for 3.3a and 3.8a, and runs a live `macos-latest`
job. Each live job verifies the executable and
the daemon and installs the proposed revision in a new Lake project.

Use the [release runner](../scripts/README.md#reproduce-one-release-job)
for the other [pinned releases](../scripts/tmux-versions.txt). When a
change affects a version boundary, check the specific cases below.
Passing both CI jobs alone cannot establish behavior between them.

| Exact tmux releases | Cases at the boundary |
| --- | --- |
| 3.3 | Refuse startup and a 3.3 daemon under a 3.8a client. |
| 3.3a | Check the minimum, control mode, named-buffer refusal, job output, program exits and a newer client on a supported daemon. |
| 3.4 | Check named buffers, control mode, printer transformations, job output and percentage splits. |
| 3.5, 3.5a | Check printer transformations and mirrored layouts. |
| 3.6, 3.6a, 3.6b | Check byte preservation and screen polling. |
| 3.7 | Check per-pane control suppression, floating panes, naming defects and argument quoting. |
| 3.7a, 3.7b, 3.7c | Check restored naming and legacy floating layouts. |
| 3.8, 3.8a | Check both control encodings, version 2 layouts, modal panes and restoration. |

The [development scripts](../scripts/README.md) reproduce the jobs,
install the exact Git revision at both ends of the supported range and
test a temporary copy of the pure classifier with its protections removed.
One missing refusal must fail the audit. See [fixture isolation][fixtures]
before adding a live test.

[display]: https://github.com/tmux/tmux/blob/0b355ae8114511e1ff6359272b164f1cdf718e80/cmd-display-message.c#L48
[printer]: https://github.com/tmux/tmux/blob/9ae69c3795ab5ef6b4d760f6398cd9281151f632/server-client.c#L3274-L3298
[printer-fix]: https://github.com/tmux/tmux/commit/5fd45b389272baa930bb3a2607abcbecdc660d7a
[quoting]: https://github.com/tmux/tmux/commit/d7a2b52da8187204de8f8b3c18b770da5205b115
[fixtures]: ../.github/CONTRIBUTING.md#isolate-tmux
