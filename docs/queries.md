# Select panes and save a request

Call [`Selection.filter`](../Tmux/Model.lean) on `snapshot.panes` to
select panes with a Lean function. Filtering and iteration reuse the same
observations without launching tmux. The first row is the first matching
pane in listing order.

Use `rows.one` when you need exactly one pane. It returns `.error .empty`
for no rows and `.error (.many n)` for more than one. With `one?`, absence
becomes `.ok none` and ambiguity remains an error. See the
[cardinality rules](architecture.md#choose-a-cardinality-rule) for all cases.

## Fetch and act

[The complete example](../Examples/Query.lean) saves a request for active
panes at least 100 cells wide. From a built checkout on Unix with tmux
3.3a or later, run the example on a private socket.

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/Query.lean
```

<!-- example Examples/Query.lean -->
```lean
import Tmux

/-! Reuse a checked request and compare two independent observations. -/

open Tmux

/-- Checks the effect of a title change with a second fetch. -/
private def labelFromQuery (c : Connection) (request : Query Pane) :
    TmuxIO String := do
  let rows ← request.fetch c
  let target ← c.onePaneRef rows
  c.setPaneTitle target "wide"
  let current ← (← request.fetch c).oneIO
  return current.title

/-- Runs the same saved request twice on a private server. -/
def main : IO Unit := do
  let wide := PanePred.widthAtLeast 100
  let request := Query.panes (PanePred.active.and wide)
  let saved ← IO.ofExcept request.encode
  let query ← IO.ofExcept (Query.decodePanes saved)
  let title ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun c => labelFromQuery c query
  IO.println title
```

After both reads and cleanup, the program prints the new title.

<!-- example Examples/Query.expected -->
```text
wide
```

The first [`Query.fetch`](../Tmux/Connection.lean) resolves one pane directly
via [`Connection.onePaneRef`](../Tmux/Scope.lean), then changes the
title. The second fetch reads the new value through `.oneIO`.

[`Query`](../Tmux/Query/Predicate.lean) covers sessions (`Query.sessions` with
`SessionPred`), windows (`Query.windows` with `WindowPred`), panes
(`Query.panes` with `PanePred`) and clients (`Query.clients` with
`ClientPred`), with matching v1 codecs (`encode`/`decode`,
`decodeSessions`, `decodeWindows`, `decodeClients`).

A cardinality error leaves the title alone. On a stale target, read a fresh
snapshot and decide which pane to address. When a write has an uncertain
outcome, inspect the server before deciding whether to act again.

## Interpret a request locally

[`Query.evaluate`](../Tmux/Query/Predicate.lean) and
[`Selection.matching`](../Tmux/Query/Predicate.lean) need a complete
observation.
A projection from `Connection.project` returns an array and cannot stand
in for a snapshot with empty relationships.

- [`PanePred.sessions`](../Tmux/Query/Predicate.lean) compares name
  prefixes in distinct sessions containing a pane.
- [`PanePred.links`](../Tmux/Query/Predicate.lean) tests window activity
  at each placement in a session.
- [`PanePred.clients`](../Tmux/Query/Predicate.lean) compares the names
  of attached clients in those sessions.

For an empty relation, [`Quantifier.any`](../Tmux/Query/Predicate.lean)
is false. Both [`Quantifier.all`](../Tmux/Query/Predicate.lean) and
[`Quantifier.noneMatch`](../Tmux/Query/Predicate.lean) are true.
`Snapshot.sessionFor?` gives `none` for a detached client. A test that
requires a parent fails on absence. Negating that test includes absence.

`Query.explain` lists all requested fields. A fetch reads sessions, window
placements, pane appearances and clients. When local socket pinning holds and
no `after-display-message` hook interferes, all four listings run in one
nonce-framed compound subprocess after connection setup (falling back to five
launches, one compound attempt plus four separate listings, when hooks
interfere). One retry on inconsistent rows can raise that to two (or ten
under fallback). Predicates run locally after the graph passes its checks. The
reads span an interval.

## Exchange version 1 requests

[`Query.encode`](../Tmux/Query.lean) and the typed decoders
([`Query.decodePanes`](../Tmux/Query.lean),
[`Query.decodeSessions`](../Tmux/Query.lean),
[`Query.decodeWindows`](../Tmux/Query.lean),
[`Query.decodeClients`](../Tmux/Query.lean)) use a Lean-specific JSON format.
This request selects panes at least 100 cells wide.

```json
{"v":1,"model":"pane","pred":["natAtLeast","width",100]}
```

The three keys are required in any order. Duplicate or extra members fail.
Each predicate is an array. Start with the case-sensitive operator name,
then supply its arguments in order.

- **Title.** [`PanePred.textEq`](../Tmux/Query/Predicate.lean) and
  [`PanePred.textPrefix`](../Tmux/Query/Predicate.lean) take `"title"` and
  a Unicode string. Use `["textPrefix","title","dev"]` for a prefix.
- **Size.** [`PanePred.natAtLeast`](../Tmux/Query/Predicate.lean) takes
  `"width"` or `"height"` and an integer from 0 through 4294967295.
- **State.** [`PanePred.boolIs`](../Tmux/Query/Predicate.lean) takes
  `"active"` or `"dead"` and a Boolean, as in `["boolIs","dead",false]`.
- **Relationships.** The operators `"sessions"`, `"clients"` and `"links"`
  take `"some"`, `"every"` or `"none"`, then a name prefix for sessions
  and clients or an activity flag for links.
  For example, `["links","some",true]` requires an active placement.
- **Composition.** [`Pred.both`](../Tmux/Query/Predicate.lean) and
  [`Pred.either`](../Tmux/Query/Predicate.lean) take two predicate
  arrays. [`Pred.negate`](../Tmux/Query/Predicate.lean) takes one.
  For example, `["negate",["boolIs","dead",true]]` excludes dead panes.

String comparisons use exact Lean strings. Bound the encoded UTF-8
document to 65536 bytes, each decoded literal to 4096 bytes and each
predicate tree to 255 nodes in 32 levels. The decoders report the path
of an invalid value. A typed fetch checks these limits before launching
a client. Keep closures, endpoints, commands and live references local.

Import [`Tmux.Proofs`](../Tmux/Proofs.lean) for two normalization laws.
[`Pred.eval_normalize`](../Tmux/Proofs/Query.lean) proves that
cancelling double negations preserves the result for each row.
[`Selection.matching_normalize`](../Tmux/Proofs/Query.lean) proves that
the full selection stays the same on that observation. Neither theorem
establishes future liveness.
