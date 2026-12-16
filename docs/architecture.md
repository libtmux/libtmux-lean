# Update a pane shared by two sessions

A window can appear in more than one session. The native
[`list-panes -a` traversal][list-panes] visits every link to that window.
The same pane can therefore occupy two rows. Count physical panes when
deciding how many commands to send.

## Select one pane

[Build the library](../.github/CONTRIBUTING.md#check-the-package), then run
[the linked-window example](../Examples/Linked.lean) on Linux with stable
tmux 3.3a or later.

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Linked.lean
```

The first session has a wide window. The second has its own window and a
link to the first at index 7. Each window contains one active pane.

| Session | Index | Window | Pane | Width in cells |
| --- | ---: | --- | --- | ---: |
| `$0` | 0 | `@0` | `%0` | 180 |
| `$1` | 0 | `@1` | `%1` | 80 |
| `$1` | 7 | `@0` | `%0` | 180 |

[`Snapshot.panes`](../Tmux/Model.lean) contains `%0` and `%1`, in that
order. Only `%0` meets the width condition. Use `paneOccurrences` for all
three rows and `sessionsContaining` for the sessions that share `%0`.

<!-- example Examples/Linked.lean -->
```lean
import Tmux

/-! Resolve a shared pane once and reject a stale target. -/

open Tmux

/-- Stops the program on an unexpected observation. -/
private def requireThat (condition : Bool) (reason : String) : TmuxIO Unit := do
  unless condition do throw (.invalid reason)

/-- Labels one pane, then checks the error after removal. -/
private def labelPane (c : Connection) : TmuxIO Unit := do
  let initial ← c.snapshot
  let window ← TmuxIO.ofExcept (initial.windows.one.mapError Error.selection)
  let original ← c.windowRef initial window.id
  let guest ← c.createSession {
    name := "guest", width := 80
    command := .program "/bin/cat" #["-u"]
  }
  c.linkWindow original guest 7

  let before ← c.snapshot
  let launches ← c.clientCount
  let selected := before.panes.filter fun p =>
    p.active && decide (p.width ≥ 100)
  let row ← TmuxIO.ofExcept (selected.one.mapError Error.selection)
  let target ← c.paneRef before row.id
  requireThat ((← c.clientCount) == launches) "selection launched a client"
  requireThat (before.paneOccurrences.size == 3 && before.panes.size == 2)
    "wrong cardinality"
  requireThat ((before.sessionsContaining row.id).size == 2) "missing link"

  c.setPaneTitle target "wide"
  requireThat ((← c.clientCount) == launches + 1)
    "expected one title change"
  let after ← c.snapshot
  requireThat ((after.sessionsContaining row.id).size == 2) "lost link"
  requireThat (selected.first?.map (·.title) == some row.title &&
    row.title != "wide")
    "old observation changed"
  requireThat ((after.findPane? row.id).map (·.title) == some "wide")
    "title missing"

  c.killPane target
  match ← (c.setPaneTitle target "gone").toBaseIO with
  | .error (.stale _) => pure ()
  | .error e => throw e
  | .ok _ => throw (.invalid "removed target accepted")

/-- Checks that the owned socket disappears before reporting success. -/
def main : IO Unit := do
  let path ← TmuxIO.run <| withPrivateServer {
    initialSession := "dev", width := 180
    command := .program "/bin/cat" #["-u"]
  } fun c => do
    labelPane c
    return c.endpoint.path
  if ← path.pathExists then throw (IO.userError "owned socket survived")
  IO.println "3 appearances, 2 panes, 1 title change, stale target refused"
```

The program verifies the earlier title, reads the new one from both
sessions' shared pane, removes the target and checks that the socket is
gone. After the supervisor identifies tmux, expect this line.

<!-- example Examples/Linked.expected -->
```text
3 appearances, 2 panes, 1 title change, stale target refused
```

The call to [`Connection.paneRef`](../Tmux/Internal/Engine.lean) checks the
snapshot origin and membership locally.
[`setPaneTitle`](../Tmux/Connection.lean) checks the local socket pin metadata
before running one command client (falling back to a separate probe only on
mismatch). The example checks that a second link causes no extra title command.

## Choose a cardinality rule

A [`Selection`](../Tmux/Model.lean) holds an ordered array and the snapshot
that supplied it. Filtering, counting, iterating and checking uniqueness
launch no clients. Use `toArray.map` to project ordinary Lean values.

- **Use the first match.** [`Selection.first?`](../Tmux/Model.lean)
  returns `none` for an empty selection and `some row` for the first match.
  It makes no uniqueness claim.
- **Require one match.** [`Selection.one`](../Tmux/Model.lean) returns
  `.ok row` for a singleton. It reports `.error .empty` for no matches
  and `.error (.many n)` for two or more, where `n` is the match count.
- **Allow absence.** [`Selection.one?`](../Tmux/Model.lean) returns
  `.ok none` or `.ok (some row)`. Two or more matches still fail.
  [`TooMany.count`](../Tmux/Error.lean) tells you how many matched.

On empty input, [`Selection.any`](../Tmux/Model.lean) returns false.
Both [`Selection.all`](../Tmux/Model.lean) and
[`Selection.none`](../Tmux/Model.lean) return true.
Use `filter` for a Lean function. Use [`matching`](queries.md) for a typed
expression you can save. Sort the projected array if your application needs
a different ordering.

## Interpret the graph

[`Connection.snapshot`](../Tmux/Connection.lean) reads sessions, linked
windows, contextual panes and attached clients in one nonce-framed compound
client launch when local socket pinning holds and no `after-display-message`
hook interferes (falling back to four listings otherwise). The acquisition
records a monotonic interval and daemon identity. Other clients may act during
it.

[`Snapshot.ofListings`](../Tmux/Model.lean) indexes identities in first-seen
order. It checks parent IDs, session slots, repeated values and complete
pane coverage at each link. `WindowLink` carries the session-local index
and active-window flag. A pane's active flag belongs to its window.

The connection retries an inconsistent observation once within the same
deadline. A second disagreement yields `Error.observation`. Avoid treating
a failed read as an empty graph. A negative query could then select a
target for the wrong reason.

A [projection](projections.md) can read just one field. It returns an
array in native order, including repeated appearances. It carries no
relationships or command authority. See
[byte framing](compatibility.md#test-the-output-boundary) and
[process observations](commands.md#interpret-the-output).

## Handle a disappearing target

Use a live reference only on the issuing connection. A foreign target
yields `Error.wrongConnection`. A removed target can yield `Error.stale`.
Closing a scope invalidates its connection. The earlier snapshot remains
readable. A server at the same address can reuse an ID.

With [`withConnection`](../Tmux/Internal/Engine.lean), supply the socket of
a running server. The owner keeps the daemon. With `withPrivateServer`, the
library starts a foreground daemon and collects it on return.

To keep the callback result even when cleanup fails, use
[`withConnectionReport`](../Tmux/Internal/Engine.lean) or
[`withPrivateServerReport`](../Tmux/Internal/Engine.lean). Both return a
[`ScopeReport`](../Tmux/Internal/Engine.lean). Learn how to
[check the two outcomes](cancel.md#account-for-cleanup).

A single [request budget](../Tmux/Process.lean) covers queueing, qualification,
subprocess IO and retries. The client drains bounded stdout and stderr
concurrently. A cancellation after dispatch can leave a mutation in effect.
[Check cancellation and cleanup](cancel.md) and read the
[operation result](commands.md#keep-the-successful-part) before taking
another action.

See [daemon qualification](compatibility.md#check-the-daemon-before-dispatch)
for endpoint replacement, [layouts](layouts.md) for pane assignments and
[the test guide](../scripts/README.md) for reproducing failures.

[list-panes]: https://github.com/tmux/tmux/blob/f07aba2f99e150d262f28844c2ccd6a8a34fb809/cmd-list-panes.c
