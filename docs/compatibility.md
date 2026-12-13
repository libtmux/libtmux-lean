# tmux compatibility plan

The [proposed client](architecture.md) targets Linux and tmux **3.3a or
newer** for core operations. The package has no client operations yet.
The observations below come from isolated experiments with real daemons.
They describe what the implementation must handle before it can claim
support.

## Check the daemon before dispatch

Preserve patch letters and compare numeric version components. Plain 3.3
is below the minimum. Qualify development builds and release candidates
separately. A successful `tmux -V` identifies the executable only.

- For an existing endpoint, probe the connected daemon without starting a
  server or triggering owner hooks. Reject unsupported or unreadable versions
  before a read, write, raw command, batch or internal operation.
- For a confirmed absent endpoint, check the executable before starting the
  server. Verify the daemon after startup. An inaccessible socket does not
  establish absence. Cleanup of an already absent server stays idempotent.
- Bind the operation to the qualified generation. On replacement, invalidate
  the old references and qualify the new daemon. A socket path, PID and
  start time help detect changes. They cannot eliminate the race between
  checking and dispatch.

One test used a 3.8a executable to reach a 3.3 daemon. The check refused a
marker write. Removing the check allowed the write. Repeat this test through
every dispatch path. Also test a supported daemon with a different compatible
client and a replacement that reuses the old pane ID.

Verify the probe with both session and global hooks, including `command-error`
where available. Use a positive control to show the hooks can fire.
`display-message` can run an [after-hook][display] before refusal. Require
a hook-free probe and reject ambiguous replies. The design assumes the
owner has preserved the built-in meanings of commands used by probes.

## Check each operation

Check all known steps, including staging and cleanup, before the first
effect. Apply these checks to direct literal tmux commands and library
plans alike. The library cannot infer arbitrary programs inside user shell
text or configured aliases.

| Operation | Proposed rule |
| --- | --- |
| Managed control client | Require 3.7 before attachment or reconnection. Test traffic during [initialization][attach]. |
| Wait for pane text | Below 3.7 choose bounded polling before attempting attachment. Join wrapped rows and fail when the pane dies before the match. |
| Mirror or stream pane bytes | Require qualified control. Polling can miss intervening bytes. |
| Named buffer deletion, rename or temporary cleanup | Require 3.4. On 3.3a a missing name can affect an unrelated top buffer. Named paste with deletion can work there, but cannot clean up a failed staging step. |
| Captured job stdout | Refuse native `run-shell` capture on 3.3a and 3.4 unless another path proves that it captures the job's output. |
| Percentage split | Use `-l 40%` for a 40 percent split. Test the `-p` defect on 3.4. |
| Break a pane | Refuse on exactly 3.7 until a repair preserves the expected window name. Check both named and unnamed cases. |
| Session and window names | On 3.7 validate names containing `:` or `.` before creation or rename. Retest on 3.7a. |
| Layouts | Check mirrored layouts from 3.5, floating panes from 3.7, and modal panes and negotiated JSON layouts from 3.8. |

## Test the output boundary

A counted field can change after tmux measures it. In an experiment with
`tmux -u`, a three-byte value `78 0d 79` became `78 5c 72 79` while its
length prefix stayed at three. The [printer in 3.4][printer] and the
[subsequent change][printer-fix] explain why byte counts need independent
checks. Of 325 version and payload pairs, 313 matched the expected bytes.
The probe caught four malformed frames each on 3.4, 3.5 and 3.5a.

Restrict counted fields to tested values and output paths. Reject inconsistent
lengths. Test [argument quoting][quoting] separately from 3.7. A limited
inverse handled the sample inputs there. A general inverse remains unproven.

On a blank pane an `after-capture-pane` hook printed the requested marker
to the client's stdout. A substring search would have reported success.
The client must distinguish pane contents from hook output or fail the
observation. Leave the owner's hooks intact. With control mode, match
replies to the pending command even when a hook produces its own block.

## Qualify the library

Use independent `ubuntu-24.04` x64 jobs with the pinned Lean toolchain.
The planned CI matrix below covers every tag tested in the study. Local
observations on Linux ARM64 do not qualify the library or the hosted jobs.

| Exact tmux releases | Cases to repeat in each job |
| --- | --- |
| 3.3 | Reject the old daemon under a new client and prevent startup with an old executable. |
| 3.3a | Exercise the floor, polling, named-buffer refusal and nested job output. |
| 3.4 | Check named buffers, printer changes, job output and percentage splits. |
| 3.5, 3.5a | Check printer changes and mirrored layouts. |
| 3.6, 3.6a, 3.6b | Confirm polling without control attachment. |
| 3.7 | Check attachment, floating panes, naming defects and argument quoting. |
| 3.7a, 3.7b, 3.7c | Check restored naming, control ordering and legacy layouts. |
| 3.8, 3.8a | Check legacy and negotiated layouts, modal panes and control ordering. |

Run the shared core cases on every eligible daemon, including linked windows,
decode failures, command outcomes, replacement and [fixture cleanup][fixtures].
For each protection, exercise a supported case and a refusal without effects.
Show that removing the protection breaks the negative test. Keep skipped or
untested behavior unverified.

Once the library enforces these rules, generate `capabilities.json` at the
repository root from the same records that dispatch reads. Use schema
`libtmux-capabilities/1`, port `lean` and the enforced minimum in `floor`.
List only handled shared IDs. Record capability thresholds, exceptions,
handling, affected APIs, commands and refusal errors. Record workarounds
by exact affected releases within the supported range. Fail on regeneration
drift or names missing from the [reference](libtmux.org.md).

[display]: https://github.com/tmux/tmux/blob/0b355ae8114511e1ff6359272b164f1cdf718e80/cmd-display-message.c#L48
[attach]: https://github.com/tmux/tmux/commit/e5a2a25fafb8ee107c230d8acad694f6b635f8bb
[printer]: https://github.com/tmux/tmux/blob/9ae69c3795ab5ef6b4d760f6398cd9281151f632/server-client.c#L3274-L3298
[printer-fix]: https://github.com/tmux/tmux/commit/5fd45b389272baa930bb3a2607abcbecdc660d7a
[quoting]: https://github.com/tmux/tmux/commit/d7a2b52da8187204de8f8b3c18b770da5205b115
[fixtures]: ../.github/CONTRIBUTING.md#isolate-tmux
