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
