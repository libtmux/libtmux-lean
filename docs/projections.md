# Read pane sizes from a running server

Use [`withConnection`](../Tmux/Internal/Engine.lean) when another program
owns the server. Supply its Unix socket path in `endpoint.path`. To
select a particular tmux binary, set
[`ConnectOptions.executable`](../Tmux/Internal/Engine.lean) to its path.

Both the binary and the running daemon must be stable tmux 3.3a or later.
A missing socket gives `Error.absent`. The borrower never starts a
replacement daemon.

## Combine fields from one pane listing

This [example](../Examples/Projection.lean) starts a private fixture for
the owner. The second connection borrows the same socket, requests two
fields and leaves the scope. The owner then reads a
[complete snapshot](architecture.md#select-one-pane) and checks the width
of the pane with that ID. The private fixture stops on success or failure.

Run from [a built checkout](../.github/CONTRIBUTING.md#check-the-package)
on Unix (`scripts/Live.lean` supervises zero leaks on Linux).

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Projection.lean
```

<!-- example Examples/Projection.lean -->
```lean
import Tmux

/-! Read pane IDs and widths through a second, borrowed connection. -/

open Tmux

/-- Both columns come from the same contextual pane listing. -/
private def sizes : Format.Schema .panes (PaneId × Nat) :=
  Prod.mk <$> Format.paneId <*> Format.paneWidth

/-- The original owner can read the pane after the borrower returns. -/
private def measurePane (owner : Connection) : TmuxIO String := do
  let rows ← withConnection { endpoint := owner.endpoint } fun guest =>
    guest.project sizes
  let #[(id, width)] := rows
    | throw (.invalid "expected a single pane occurrence")
  let snapshot ← owner.snapshot
  let some pane := snapshot.findPane? id | throw (.stale id.render)
  unless pane.width == width do throw (.observation "pane resized")
  return s!"{id} spans {width} cells"

/-- Use an owned server to run the borrowing example in isolation. -/
def main : IO Unit := do
  let result ← TmuxIO.run <| withPrivateServer {
    width := 180, command := .program "/bin/cat" #["-u"]
  } measurePane
  IO.println result
```

After the supervisor's identification line, compare the observed width.

<!-- example Examples/Projection.expected -->
```text
%0 spans 180 cells
```

The borrower uses one qualification client and one listing client for
`project` after opening the connection. The
[typed schema](../Tmux/Format.lean) supplies both the field order and the
decoder. [`Prod.mk`](https://lean-lang.org/doc/reference/4.37.0/Basic-Types/Tuples/#Prod___mk)
builds a pair. `<$>` and `<*>` combine it with the two decoders. Lean
rejects a combination of fields with different sources.

## Decide when you need a graph

A projection keeps the order and repeated appearances of the native
listing. A shared window can make one physical pane appear twice.
Use `snapshot.panes` when counting targets. Resolve references on the
connection that will issue the command. Borrowing the same socket does
not let you reuse another connection's [references](architecture.md#handle-a-disappearing-target).

Newer fields retain their own version checks even inside a combined
schema. For example, `Format.paneModal` requires tmux 3.8. An unsupported
request fails before the listing starts. A pane that disappears between
reads can yield `Error.stale`. A resize in this example yields
`Error.observation`. Start with a new snapshot if you need the current
dimensions.

Before using a socket outside this example, check the
[filesystem and daemon requirements](compatibility.md#check-the-daemon-before-dispatch)
and the [wire format limits](compatibility.md#test-the-output-boundary).
Borrowing leaves the server running. Any commands you choose to execute
can still change the owner's sessions.
