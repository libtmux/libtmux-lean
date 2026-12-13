# Lean client design

Suppose you want to label the only active pane at least 100 cells wide.
Two sessions share its window. A server-wide listing can return the pane
twice. Counting those rows would reject a unique match. Sending a command
for each row would change the same pane twice.

The [Lake package](../lakefile.toml) provides an empty `Tmux` module.
**The client API below is a proposal.** No tmux operation ships yet.
The [compatibility plan](compatibility.md) defines the evidence needed for
support. The [site plan](libtmux.org.md) covers the public reference.

## Select one pane

An isolated tmux exercise produced these rows from `list-panes -a`.
The [listing code][list-panes] visits each session's window links.

| Session | Index | Window | Pane | Width in cells | Active in window |
| --- | ---: | --- | --- | ---: | --- |
| `$0` | 0 | `@0` | `%0` | 180 | Yes |
| `$1` | 0 | `@1` | `%1` | 80 | Yes |
| `$1` | 7 | `@0` | `%0` | 180 | Yes |

1. Acquire a `Snapshot` through `connection.snapshot`. This step performs IO.
   Retain all three links and both distinct panes.
2. Apply `snapshot.panes.filter` with the Boolean predicate
   `fun p => p.active && decide (p.width ≥ 100)`. This reads captured values.
3. Require `one`. The only matching pane is `%0`.
4. Resolve `connection.paneRef snapshot pane.id`. Reject a foreign observation,
   an unknown ID or a known change of server generation.
5. Call `connection.setPaneTitle` on the reference. A fresh read can confirm
   the new title. The earlier observation keeps its original title.

A separate Lean experiment exercised this sequence on the candidate releases
from 3.3a through 3.8a. Each run issued one title command. Its supervisor
owned the server. A production connection still needs to keep a replacement
server from receiving a command intended for the previous one.

## Keep links and identities separate

Use distinct `SessionId`, `WindowId` and `PaneId` types with strict parsers for
`$N`, `@N` and `%N`. Names and indices can change. IDs identify objects for
their lifetime on one daemon. A new daemon at the same path can reuse `%0`.

A `WindowLink` carries the session, window, index and active-window flag.
The pane belongs to the window. Follow links to find the sessions containing
it. Unlinking a window requires a placement. Killing a window affects every
session that links it. An `AttachedClient` describes a real tmux client.
The library's `Connection` owns its transport and selects an endpoint.

Record the acquisition interval, connection, generation and coverage.
Normalize repeated entities in first-seen order. Keep contextual occurrences
available separately. If required rows disagree or a parent disappears,
retry the entire read within a budget or report an inconsistent observation.
Dropping rows could make a negative query succeed incorrectly.

Several commands can observe different instants. A well-formed snapshot
establishes consistency of the stored graph. A later action can still lose
its target. Keep partial projections distinct from the complete graph so
an unloaded relationship cannot look empty.

## Separate selection from acquisition

An ordered `Selection α` holds an `Array α` and shares its source snapshot.
Filtering, counting, iterating and checking uniqueness launch no clients.
Use `toArray.map` to project plain values. Preserve order and origin across
filters. Sort explicitly for a stable choice across separate observations.

| Operation | No rows | One row | Several rows |
| --- | --- | --- | --- |
| `first?` | `none` | First row | First row |
| `one` | Empty error | Row | Error with count |
| `one?` | Success with `none` | Success with `some` | Error with count |

Use `filter` for an ordinary `α → Bool` function. On an empty selection,
`any` returns false and both `all` and `none` return true. Use propositions
to state laws about these computations.

Add `matching` when callers need inspectable predicates. A closed expression
can restrict text prefixes to string fields and numeric comparisons to
widths. Keep arbitrary functions out of serialized expressions. Interpret
predicates locally first. Before moving a comparison to tmux, check that both
evaluators agree on numeric ordering, text and missing values.

A reusable `Query α` describes what to acquire. Each `request.fetch connection`
performs a fresh read. A caller can use the resulting `rows.snapshot` to
resolve a target without fetching again. Validate field and relationship
requirements before evaluation, even when the result would be empty.

## Decode output before interpreting text

Derive the tmux [format string][formats] and decoder from one ordered schema.
Each field describes the object, required context, version, type, acquisition
method and meaning of an empty value. Reserve `Option` for actual absence.
Report unsupported, unrequested, unavailable and malformed data separately.

For stable fields, consider a counted frame such as
`#{n:pane_id}:#{pane_id},`. Read the decimal byte count, colon, payload and
comma. Consume the record terminator only after the last field. A newline
inside a payload is data. Bound lengths, check full consumption and report
the field and byte offset on failure. Decode text with checked UTF-8.

The count and value are evaluated separately. Process names and paths can
change between lookups. Request those projections explicitly and require
a single evaluation on a qualified output path. Even stable fields need
[printer checks](compatibility.md#test-the-output-boundary).

Give layouts their own versioned decoder. Keep the tiled tree separate from
floating placement, stacking and modal state. Restrict non-overlap laws to
tiles. A legacy layout and the negotiated JSON subset need separate tests.

## Account for effects

Use `TmuxIO α` for [`EIO Tmux.Error α`][eio] and `Except` for pure validation.
Pair each `Command α` with its requirements, structured arguments and result
decoder. Return the ID reported by creation. A split can return a `PaneRef`
directly, even if the pane moves before the next read.

Keep literal text, key tokens, shell programs and direct argument vectors
distinct. Sending text leaves Enter to a separate key operation. A subprocess
argument vector still passes through tmux's own parser. Encode control lines
separately. Expose capture as bytes with an explicit checked text conversion.

Freeze identities before a bulk action. Deduplicate targets within that one
action and retain intentional sequences on the same pane. If a split succeeds
and sending text loses its reply, return the created ID and the uncertain
send outcome. Repeating the split could create a second pane.

Report rejection before dispatch, confirmed outcomes and uncertainty after
dispatch separately. Include bounded diagnostics and preserve cleanup errors
alongside any useful result. Cancellation cannot undo an accepted command.

## Own the process lifetime

Start with an explicit executable, endpoint and subprocess transport. Bound
independent reads and serialize dependent work. Drain both output pipes
concurrently, limit retained bytes, close stdin and reap the child. Give
shutdown a deadline. Test blocked writers, inherited pipes and cancellation
during each phase on the [pinned Lean runtime][process].

A borrowed connection releases only its clients. A private scope also
stops the daemon it started and removes its own temporary directory.
An external supervisor keeps ownership of its server and cleanup.

Make [control mode][control] optional. Use one writer, bounded queues and
matched reply guards. A line beginning with `%` may be command output.
Distinguish replies, hook output and notifications. Expose raw events,
coalesced snapshots and ordered pane bytes separately. Attachment to a
session limits which pane output the client can see.

## Verify the package boundary

Start with one Lake package, `libtmux`, and the `Tmux` namespace. Plan a
`Tmux.Pure` import for offline decoding and selection. Keep the runtime on
Lean and `Std`. Isolate toolchain-specific process code and optional control,
proof and documentation dependencies.

- Prove ID parsing, supported frame round trips and independence from input
  chunk boundaries. Compare with independently obtained tmux bytes.
- Prove that normalization preserves links and produces unique entities,
  that `one` succeeds exactly for a singleton and that query rewrites
  preserve interpretation.
- Test that a window ID cannot target a pane and a string predicate cannot
  accept a width. Check theorem assumptions and reject admitted proofs.
- Build an external Lake consumer. Exercise public imports, examples, the
  test driver and explicit documentation lint checks. Import the pure
  module in an environment without tmux.

Prioritize the identity graph, fixed schemas, ordinary filters and explicit
commands. Before claiming support, demonstrate safe dispatch across daemon
replacement, reliable capture with owner hooks and bounded cleanup after
cancellation. Add saved queries and persistent observation as their own
contracts become testable.

[list-panes]: https://github.com/tmux/tmux/blob/f07aba2f99e150d262f28844c2ccd6a8a34fb809/cmd-list-panes.c
[formats]: https://github.com/tmux/tmux/wiki/Formats
[eio]: https://lean-lang.org/doc/reference/4.36.0/IO/Logical-Model/
[process]: https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/runtime/process.cpp
[control]: https://github.com/tmux/tmux/wiki/Control-Mode
