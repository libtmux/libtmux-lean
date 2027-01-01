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

## Run a program and read its exit status

[`Connection.runProgram`](../Tmux/OwnedProgram.lean) starts an argument
vector in a new pane, waits for the program to end and returns its exit and
what it printed. It requires stable tmux 3.7 or newer. On an older daemon
every program call raises `Error.unsupported` naming `program-owned` before
it sends a command, so no pane appears. The example starts a private server
and stops it before returning.

<!-- example Examples/Program.lean -->
```lean
import Tmux

/-! Run a program in its own pane and read how it ended. -/

open Tmux

/-- Print each argument on its own row, then keep running. -/
private def script : String := "printf '%s\\n' \"$@\"; exec sleep 600"

/-- Name an exit the way a shell user reads it. -/
private def describe : OwnedProgram.Exit → String
  | .exited status => s!"exit status {status}"
  | .signaled signal => s!"signal {signal.name.getD "unnamed"}"

/-- Run one program to its end, then read and stop a second one. -/
private def demo (c : Connection) : TmuxIO (Array String) := do
  let session ← c.oneSessionRef (← c.snapshot).sessions
  let first ← c.runProgram session #["/bin/sh", "-c", "exit 7"]
  let words :=
    #["/bin/sh", "-c", script, "sh", "two words", "$HOME", "", "end;"]
  let (printed, second) ← c.withProgram session words fun program => do
    let _ ← c.waitForText program.pane "end;"
    let printed ← TmuxIO.ofExcept (← program.collect).text
    program.terminate
    return (printed, ← program.wait)
  let panes := (← c.snapshot).panes.size
  return #[s!"First program: {describe first.exit}", "Second program printed:",
    printed.trimAsciiEnd.toString, s!"Second program: {describe second}",
    s!"Panes left: {panes}"]

/-- Print both exits after the private server has stopped. -/
def main : IO Unit := do
  let lines ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } demo
  for line in lines do IO.println line
```

The first program leaves with status 7. The second receives four arguments
and prints one per row. The space, the dollar sign, the empty argument and
the final semicolon arrive as written. Its rows are read while it still
runs. It is then stopped with `SIGTERM`, so it reports a signal and no
status. Afterwards only the server's first pane is left.

<!-- example Examples/Program.expected -->
```text
First program: exit status 7
Second program printed:
two words
$HOME

end;
Second program: signal TERM
Panes left: 1
```

Use [`Connection.startProgram`](../Tmux/OwnedProgram.lean) for a handle you
close yourself, or [`Connection.withProgram`](../Tmux/OwnedProgram.lean) to
close it on every path. The handle's `pane` is an ordinary reference, so
`sendText` and `waitForText` work on a program that reads input.

- **The program receives the words you pass, unchanged.** tmux starts two
  or more words directly and hands a single word to a shell, so a one-word
  program runs through `/usr/bin/env`, which replaces itself with the
  program. A one-word name that starts with `-` raises `Error.invalid`. One
  that contains `=` also needs `nice` in the `PATH`, because `env` would take
  the name for a variable.
  A program that cannot be executed still ends with a status: tmux reports
  1 for two words or more, and `env` exits with 127 for one word it does
  not find.
- **Arguments, variables and directory share one tmux request.** tmux
  [refuses a request over 16 KiB][long], and the start uses up to 1,500
  bytes of it. Beyond that it raises `Error.command` and leaves no pane. Put
  longer text in a file.
- **The program starts with the session's environment, except for `PATH`.**
  Variables set for the session with `set-environment` reach it, and
  `Options.env` adds variables for this program alone. tmux
  [replaces `PATH`][path] with the one of the process that calls the
  library, and searches that one for a program name without a slash. To use
  another, put `PATH` in `Options.env`. Such a program runs through
  `/usr/bin/env` too, so the rules for one word above hold for it.
- **The exit is kept even when the program ends at once.** The pane gets
  `remain-on-exit` before the program starts, so tmux keeps the pane and
  its status. [`OwnedProgram.wait`](../Tmux/OwnedProgram.lean) reads
  `pane_dead_status` and `pane_dead_signal` until tmux has recorded one, at
  most ten times a second, with one tmux client per reading. A child that
  keeps the pane's terminal open does not hide the exit. tmux can then leave
  the terminal open until the child ends, so `wait` gives it half a second
  to read the last output and returns the exit.
- **`wait` lets a log finish.** When `pipe-pane` sends the pane's output to a
  command, that command can still have output to read after the program has
  ended, and removing the pane throws it away. `wait` and `runProgram` wait
  for the command until the request's deadline and then return the exit, so
  a long log needs a longer timeout. `poll` and `close` do not wait for it.
- **A signal is reported by number, by name or both.** tmux prints a number
  on Linux and a name on macOS.
  [`OwnedProgram.Signal`](../Tmux/OwnedProgram.lean) has both for signals
  numbered alike there, such as `TERM` and `KILL`, and one of them
  otherwise.
- **A wait that runs out raises `Error.deadline`.** `wait` raises it when
  the request's timeout passes, and the program keeps running. Wait again,
  call [`OwnedProgram.terminate`](../Tmux/OwnedProgram.lean) or close the
  handle. The timeout of `runProgram` covers the run and defaults to five
  seconds, so pass `{ timeout := 60000 }` for a one-minute build. Reading
  the output afterwards has at least two seconds.
- **`terminate` signals the program the handle started and nothing else.**
  Children the program leaves behind get no signal. A shell that the tmux
  daemon starts sends it, so it reaches a program in a container when only
  the daemon's socket is shared. The shell first checks that the process
  tmux named at the start is a child of the daemon and has the start time
  recorded then. A program that closed its terminal gets the signal too.
  When the system does not show that, `terminate` raises `Error.protocol`
  and sends nothing. After a respawn it raises `Error.stale`.
- **A respawned pane has no exit to report.** A respawn puts another
  program in the pane. `poll`, `wait`, `collect`, `terminate` and
  `runProgram` then raise `Error.stale`, also after the replacement has
  ended. `close` and the end of `withProgram` leave the pane to whoever
  respawned it and raise nothing. The pane keeps `remain-on-exit` from the
  start of your program. The handle knows its program by the pane option
  `@libtmux-program-start`, so a pane on which another client changes or
  unsets that option counts as respawned too.
- **From tmux 3.8 one respawn goes unnoticed.** tmux 3.8
  [names no process][pid] once the pane's terminal is closed, so only the
  start command tells a respawn then. When somebody respawns the pane with
  the same command, or with none, and the replacement has ended or closed
  the terminal before a call on the handle saw it, it passes for the
  program. Its exit and output are returned, and `close` removes its pane.
  On tmux 3.8 itself a pane emptied with `respawn-pane -E` passes for the
  program as well. It reads as ended by the hang-up signal, or as still
  running when the program had ended before. From 3.8a such a pane counts as
  respawned.
- **Your hooks run, and a failing one does not fail the start.** tmux runs
  hooks such as `after-new-window` for the commands the library sends. One
  that prints or fails changes neither a start nor its result. One that
  waits uses up the time of the request it runs in, so a start, a `poll` or
  a `close` can reach its deadline. A start that does removes its pane. A
  pane that a hook splits off is not the program's, so it stays after
  `close`.
  `collect` and `runProgram` raise `Error.protocol` while an
  `after-capture-pane` or `after-display-message` hook is set, because its
  output cannot be told from the program's.
- **Before tmux 3.8 a hook of yours can end the server when you cancel.** A
  hook that runs `run-shell` waits for that job. When the job prints
  something or fails after the client has gone, tmux 3.7
  [writes to that client all the same][print] and dies, with every session
  on it. The client goes when a call is cancelled or runs out of time. What
  the library itself runs in the daemon does not do this. Let the job of
  such a hook print nothing and end with status 0. tmux 3.8
  [checks for the lost client][lost].
- **The output is the pane's text, within limits.**
  [`OwnedProgram.collect`](../Tmux/OwnedProgram.lean) reads the pane's
  grid as plain text. Escape sequences have taken effect, colors are left
  out and blank rows at the end are dropped.
  [`OwnedProgram.Limits`](../Tmux/OwnedProgram.lean) allows 2000 rows of
  history and one mebibyte by default and keeps the end.
  `Output.truncated` says that one of these limits left something out, or
  that the last rows may be missing because the program has ended and tmux
  has not closed its terminal yet.
  It says nothing about rows that tmux itself does not keep: the oldest ones
  beyond the session's `history-limit`, those that the program or another
  client clears, those below the cursor when the window gets lower, and
  those that scroll off on the alternate screen, which full-screen programs
  use.
- **The end of the output can be missing.** This happens when the program
  exits right after writing. tmux [closes the pane's terminal][closes]
  when it collects the program. From 3.7 it [looks for unread
  output][every] on every pane first ([release notes][notes]), which does
  not end the loss: measured on Linux, it still happens on tmux 3.8. The
  exit status and signal are exact even then. A program whose last rows
  matter should stay alive until they are on the screen, as the second
  program in the example does.
- **Closing removes the program's pane and no other.**
  [`OwnedProgram.close`](../Tmux/OwnedProgram.lean) does it, and the window
  goes with its last pane. A pane that another client split off or swapped
  into the window stays, with the window. A program that is still running
  loses its terminal and gets the hang-up signal. One that ignores that
  signal outlives `close`, and outlives a respawn too, so call `terminate`
  first to end it.
- **A scope removes the pane on every path.** `withProgram` and `runProgram`
  close after success, failure and cancellation. They wait up to 30 seconds
  for other calls on the connection, and the removal then has a deadline of
  its own. If it fails they raise `Error.cleanup` with the body's error
  inside. [`Connection.withProgramReport`](../Tmux/OwnedProgram.lean) and
  [`Connection.runProgramReport`](../Tmux/OwnedProgram.lean) return an
  [`OwnedProgram.Report`](../Tmux/OwnedProgram.lean) instead. It keeps the
  body's value or the run's exit and output beside that failure, and the
  handle whose `close` tries the removal again.
- **A lost daemon is `Error.absent`.** The daemon that holds the program
  can end, lose its socket or have the socket taken by another daemon.
  `startProgram`, `runProgram`, `withProgram` and every call on the handle
  then raise `Error.absent`, the first to find it out and all after it.
  There is one exception. When the body of `withProgram` failed for another
  reason, the result is `Error.cleanup` with the body's error inside.
  `Error.absent` does not say that the pane is gone, because a daemon
  without its socket still runs. A daemon that runs but does not answer is
  not lost. A call then raises `Error.deadline`, or `Error.cleanup` with it
  inside when the daemon still holds the client's output open.
  `Error.closed` means that the connection has ended.
- **A failed start leaves only a pane that may be another client's.** A
  start removes its pane when it fails. Another client or a hook can put a
  program of its own into the new pane before yours is there. The start then
  fails, leaves that pane and names it in `Error.cleanup`. tmux can also cut
  off the record it keeps of the program, as when the machine holds it up.
  The start then completes the record and reads it once more. If that fails
  too, nothing tells the program from another client's, so that pane stays
  and is named as well.
- **A cancelled start can leave a window until its placeholder ends.** A
  start that is cancelled or runs out of time removes the pane tmux has
  named by then. Without a name it looks for the one pane that runs exactly
  its placeholder. When it cannot ask, or a hook has opened a second pane
  with the same command, the error says so and the window stays. It runs
  only the placeholder, which ends two seconds after the request's timeout.
  tmux then closes the window unless `remain-on-exit` keeps it.
  `tmux list-panes -a -f '#{m:*LIBTMUX_PROGRAM=*,#{pane_start_command}}'`
  lists such panes.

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

[closes]: https://github.com/tmux/tmux/blob/3.7/server-fn.c#L325-L334
[every]: https://github.com/tmux/tmux/blob/3.7/window.c#L372-L384
[long]: https://github.com/tmux/tmux/blob/3.8/client.c#L371-L378
[lost]: https://github.com/tmux/tmux/blob/3.8/file.c#L183-L192
[notes]: https://github.com/tmux/tmux/blob/3.7/CHANGES?plain=1#L50
[path]: https://github.com/tmux/tmux/blob/3.8/spawn.c#L413-L424
[pid]: https://github.com/tmux/tmux/blob/3.8/format.c#L2580-L2585
[print]: https://github.com/tmux/tmux/blob/3.7/file.c#L183-L191
