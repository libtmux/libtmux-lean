# Handle zero, one and many matches

Start with [`Tmux.Pure`](../Tmux/Pure.lean) to explore selection without
a tmux installation. Use a [Lean 4.37.0 checkout](../.github/CONTRIBUTING.md#set-up-lean)
of the library. This [program](../Examples/Offline.lean) constructs the
four input listings in memory. An empty client listing records that no
clients were present. Missing window or pane rows can make the graph
inconsistent. `Snapshot.ofListings` reports the problem before selection.

```console
$ lake --wfail build +Tmux.Pure
```

```console
$ lake env lean --run Examples/Offline.lean
```

<!-- example Examples/Offline.lean -->
```lean
import Tmux.Pure

/-! Select panes from a complete recording without opening a connection. -/

open Tmux

/-- Two panes share a window in one session. No clients were attached. -/
private def recording : Listings :=
  let session : Session := ⟨⟨0⟩, "dev"⟩
  let window : Window := ⟨⟨4⟩, "build", 181, 30⟩
  let link : WindowLink := ⟨session.id, window.id, 0, true⟩
  let left : Pane := ⟨⟨7⟩, window.id, "editor", 100, 30, true, false⟩
  let right : Pane := ⟨⟨9⟩, window.id, "log", 80, 30, false, false⟩
  { sessions := #[session], windows := #[(link, window)]
    panes := #[⟨link, left⟩, ⟨link, right⟩], clients := #[] }

/-- Require one match and keep each cardinality failure distinct. -/
private def describe (rows : Selection Pane) : String :=
  match rows.one with
  | .ok p => s!"{p.id} {p.title}"
  | .error .empty => "No pane"
  | .error (.many n) => s!"Choose from {n} panes"

/-- Show the empty, singleton and ambiguous cases in order. -/
def main : IO Unit := do
  let snapshot ← IO.ofExcept (Snapshot.ofListings recording)
  let panes := snapshot.panes
  IO.println (describe (panes.filter (·.dead)))
  IO.println (describe (panes.filter (·.active)))
  IO.println (describe panes)
```

The recorded panes are both alive. Only the editor is active.

<!-- example Examples/Offline.expected -->
```text
No pane
%7 editor
Choose from 2 panes
```

Every selection keeps the same observation and relative order. When a
caller accepts absence, use [`one?`](architecture.md#choose-a-cardinality-rule)
and handle `.ok none`. Multiple rows still return a count in the error.
Use `first?` only when the first observed row is enough. See
[the exact cardinality laws](proofs.md) for the array represented by
each successful lookup.

This program writes three lines to stdout. It opens no socket, launches
no client and needs no cleanup. You can [save the predicate](queries.md)
for a later fetch. To change a pane, start with a
[live observation](architecture.md#select-one-pane). Resolving a target
from the recording gives `Error.wrongConnection`.
