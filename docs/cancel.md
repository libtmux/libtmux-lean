# Cancel a request and inspect the result

Pass a [`CancelToken`](../Tmux/Process.lean) to a request that you may
need to stop. The signal is shared by every copy and stays set. Use a
new token or omit it for a later observation. The request deadline includes
queueing, daemon qualification and client IO.

## Cancel before a title change

Run [the example](../Examples/Cancel.lean) from a
[built checkout](../.github/CONTRIBUTING.md#check-the-package) on Unix
with stable tmux 3.3a or later. It deliberately cancels the request before
dispatch so the result is reproducible. The second snapshot reads the same
pane from the private server and compares its title. Each snapshot normally
uses one compound client launch (falling back to four listings when an owner
hook interferes) after local pin checks.

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Cancel.lean
```

<!-- example Examples/Cancel.lean -->
```lean
import Tmux

/-! Inspect a cancelled request and the outcome of scope cleanup. -/

open Tmux

/-- Request cancellation before the write and check the original title. -/
private def cancelTitle (c : Connection) : TmuxIO Unit := do
  let before ← c.snapshot
  let pane ← before.panes.one
  let target ← c.paneRef before pane.id
  let token ← CancelToken.new
  token.cancel
  let write := c.setPaneTitle target "changed" { cancel := some token }
  match ← write.toBaseIO with
  | .error (.cancelled failure) =>
    if failure.uncertain then throw (.cancelled failure)
  | .error e => throw e
  | .ok () => throw (.invalid "unexpected dispatch")
  let after ← c.snapshot
  let some current := after.findPane? target.id | throw (.stale pane.id.render)
  unless current.title == pane.title do throw (.observation "title changed")

/-- Preserve teardown diagnostics even when the body returns an error. -/
def main : IO Unit := do
  let report ← withPrivateServerReport {
    command := .program "/bin/cat" #["-u"]
  } cancelTitle
  for issue in report.cleanup do IO.eprintln issue
  TmuxIO.run (TmuxIO.ofExcept report.result)
  IO.println "Cancelled before dispatch. Title unchanged."
```

On a clean exit the program prints one line.

<!-- example Examples/Cancel.expected -->
```text
Cancelled before dispatch. Title unchanged.
```

## Recover after dispatch

Check [`Failure.stage`](../Tmux/Error.lean) and
[`Failure.uncertain`](../Tmux/Error.lean) before deciding what to do
next. A cancellation can interrupt a client after the server has accepted
its command.

| Observation | Next action |
| --- | --- |
| The write was cancelled before dispatch | Decide whether the caller still wants the operation. |
| The outcome is uncertain or the client lost its reply | Read the current graph. Reconcile a title or a created ID before another write. |
| A split succeeded but the send failed | Keep the ID from the [plan report](commands.md#keep-the-successful-part). |
| The connection is closed or its generation changed | Reconnect and select targets from a new observation. |
| A control stream lost bytes | Report the gap and follow the [stream recovery steps](control.md). |

## Account for cleanup

[`withPrivateServerReport`](../Tmux/Internal/Engine.lean) waits for
teardown after the callback. The returned
[`ScopeReport`](../Tmux/Internal/Engine.lean) separates the two outcomes.

- [`ScopeReport.body`](../Tmux/Internal/Engine.lean) keeps the result of
  setup and the callback, even when cleanup fails.
- [`ScopeReport.cleanup`](../Tmux/Internal/Engine.lean) lists the cleanup
  failures. Inspect these diagnostics locally before sharing them.
- [`ScopeReport.result`](../Tmux/Internal/Engine.lean) returns the body
  result on a clean exit. Otherwise it reports the cleanup error and
  preserves any earlier failure.

The same rule applies to [`pasteTextReport`](../Tmux/Buffers.lean).
A successful paste can outlive a failed deletion of the temporary named
buffer. Inspect that buffer on the original daemon and avoid sending
the same input twice. When [borrowing](projections.md), the owner keeps
the daemon after the callback, including any effects it already accepted.
