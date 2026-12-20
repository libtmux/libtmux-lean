# Watch pane output

Use [`Connection.waitForText`](../Tmux/Capture.lean) when a visible
string is enough. On stable tmux 3.3a and later it polls joined screen
rows, rejects a dead pane and checks for ambiguous hook output. No client
attaches. A match says only that the text appeared on the screen.

To read process bytes as they arrive on tmux 3.3a or later, import
[`Tmux.Control`](../Tmux/Control.lean) and open a control client on one
session. This changes the server's attached client list and can trigger
the owner's hooks. The library asks tmux to ignore this client's size
when choosing window dimensions. Per-pane output suppression via
[`Control.setOutput`](../Tmux/Control.lean) requires tmux 3.7 or later.

## Observe one echo

From a checkout with [Lean 4.37.0 and tmux](../.github/CONTRIBUTING.md#set-up-lean),
build the optional module and run [the example](../Examples/Control.lean).
It starts a [private server](../Tmux/Scope.lean) with `cat` in
its only pane. The terminal echoes `ready` as you type. Without Enter,
`cat` itself waits for the rest of the line.

```console
$ lake --wfail build Tmux +Tmux.Control
```

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Control.lean
```

<!-- example Examples/Control.lean -->
```lean
import Tmux
import Tmux.Control

/-! Observe one echo on a private server, with an explicit polling fallback. -/

open Tmux

/-- Check the echo before printing the result. The scope owns both clients. -/
def main : IO Unit := do
  TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun c => do
    let graph ← c.snapshot
    let pane ← c.onePaneRef graph.panes
    if c.supports .control then
      let session ← c.oneSessionRef graph.sessions
      c.withControl session { delivery := .bytes } fun client => do
        let expected := "ready".toUTF8
        let untilMs := (← IO.monoMsNow) + 5000
        let _ ← client.sendText pane "ready"
        let mut seen := ByteArray.empty
        while seen.size < expected.size do
          let ms := untilMs - (← IO.monoMsNow)
          let left := Std.Time.Millisecond.Offset.ofNat ms
          let chunk ← client.nextOutput { timeout := left }
          if chunk.pane == pane.id then seen := seen ++ chunk.bytes
        unless seen == expected do throw (.protocol "unexpected echo")
    else
      c.sendText pane "ready"
      discard <| c.waitForText pane "ready"
  IO.println "ready"
```

After the supervisor identifies tmux, the program prints one line.

<!-- example Examples/Control.expected -->
```text
ready
```

On 3.3a through 3.6b the attached client supports events, snapshots, byte
streams and typed command parity, while per-pane suppression via `setOutput`
requires 3.7. When `c.supports .controlPaneOff` is false, calling `setOutput`
returns `Error.unsupported` before dispatching.

## Choose one reader

Set [`Control.Options.delivery`](../Tmux/Control/Channel.lean) when opening
the client. Use one reader per attachment. The callback starts after the
library checks the attach reply, subscribes to pane changes and verifies
the client, session and daemon on the same stream. Events received during
setup count toward the queue limits.

- **Read events.** Pair
  [`Control.Delivery.events`](../Tmux/Control/Channel.lean) with
  [`Control.nextEvent`](../Tmux/Control.lean). You receive notifications,
  pane chunks and server-generated blocks in order. Unknown notifications
  retain their bytes.
- **Follow pane output.** Pair
  [`Control.Delivery.bytes`](../Tmux/Control/Channel.lean) with
  [`Control.nextOutput`](../Tmux/Control.lean). Each chunk carries its
  pane ID. Check that ID even if you see only one pane.
- **Watch the graph.** Pair
  [`Control.Delivery.snapshots`](../Tmux/Control/Channel.lean) with
  [`Control.nextSnapshot`](../Tmux/Control.lean). The first call reads a
  full snapshot. Later calls can combine several observed changes into
  one read.

[`Control.listPanes`](../Tmux/Control.lean) and
[`Control.snapshot`](../Tmux/Control.lean) read server state over the control
channel with zero subprocesses. Output notifications cover the attached session.
The watch uses its notifications to trigger
[fresh control snapshots](architecture.md#interpret-the-graph). A change
elsewhere may never trigger one. The handle type `Control mode` indexes the
chosen delivery contract so mismatched readers are rejected at compile time.

In events mode [`Control.setOutput`](../Tmux/Control.lean) can suppress
future output on tmux 3.7 or later. Already queued data can still arrive. When
all attached clients turn output off, [tmux can suspend reads][off] from the
pane. A second observer in the [delivery test](../Tests/Control.lean) checks
what the pane actually printed. Pausing and continuing can leave a gap. The
byte reader statically disallows `setOutput` and reports a gap if the server
pauses delivery.

## Resolve a failed request

[`Connection.withControlReport`](../Tmux/Control.lean) retains the callback
result, terminal error, exit code, bounded stderr and cleanup failures.
Inspect [`Control.Report.result`](../Tmux/Control/Channel.lean) even
after catching an exception in the callback. This report includes stream
failures that a [connection scope](cancel.md#account-for-cleanup) cannot see.

- **The queue fills.** Request overflow before a write leaves the client
  usable. A full event queue ends delivery. Consume the retained prefix,
  report the gap and start a new attachment if the caller accepts it.
- **A command fails.** Each [receipt](../Tmux/Control/Channel.lean)
  belongs to one matching [guard pair](../Tmux/Control/Protocol.lean).
  A guarded rejection can leave the client usable for the next request
  and still yield exit status one at shutdown.
- **A call is cancelled.** Cancelling a reader leaves the client usable.
  An interruption after dispatch abandons the attachment. If
  [`Failure.uncertain`](../Tmux/Error.lean) is true, inspect the effect
  with a fresh observation before deciding whether to retry. Check
  [partial command results](commands.md#keep-the-successful-part).
- **The client disconnects.** End the old stream. Open another
  `withControl` scope with a current session reference. No automatic
  reconnect or replay occurs. The old handle stays closed.

The callback owns the subscription. Return after joining any calls you
started. Shutdown closes input and collects both readers and the process. On
Unix the adapter resolves `kill` on `PATH` to stop the owned group if needed.
[Lean 4.37's input extraction][stdin] preserves the PID but drops the
group flag. The [pipe tests](../Tests/ControlPipe.lean) cover a stalled
writer and a child that leaves the output pipe open.

## Read a negotiated layout

[`Control.windowLayout`](../Tmux/Control.lean) returns the legacy layout
by default. On tmux 3.8 or later set `newLayouts := true` when attaching
to request version 2. A second attachment can still use the legacy
encoding. See [layout geometry](layouts.md#read-the-geometry) and the
[release boundaries](compatibility.md#check-each-operation).

## Throughput and runtime limits

On Lean 4.37.0, the control reader reads one byte per call (`Handle.read 1`
in [`Transport.lean`](../Tmux/Control/Transport.lean)) because
`IO.FS.Handle.read` delegates to blocking `std::fread`. Internal wait gates
use a monotonic-epoch `Gate` with 1 to 5 ms bounded `IO.sleep` backoff
because `Std.Condvar` has no timed wait and `Std.Async.Timer` /
`Selectable.one` triggers the exit-139 race fixed in #50.

Measured on WSL2 linux-arm64 against tmux 3.4 with
[`scripts/Benchmark.lean`](../scripts/Benchmark.lean) (51 panes, 6 windows,
2 sessions):

- `Control.setPaneTitle`: 1 ms avg (20 iterations)
- `Connection.setPaneTitle`: 5 to 7 ms avg (20 iterations)
- `snapshot` (50 panes): 8 to 11 ms avg (10 iterations)
- `queryRows` (narrow) vs `Query.fetch`: 12 ms vs 12 to 19 ms avg (10 launches)
- Control output stream (65,536 bytes): 51 to 79 ms (0.8 to 1.2 MB/s)

[off]: https://github.com/tmux/tmux/blob/81f88f8517c9fc5371b56cf117530c6b477c96ac/server-client.c#L1663-L1750
[stdin]: https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/runtime/process.cpp#L550-L555
