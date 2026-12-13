module

public import Tmux.Layout
import all Tmux.Layout

/-! Observable properties of the pane inventory in both native layout encodings. -/

namespace Tmux.Layout

/-- Both decoders validate the resulting inventory, including any floating panes. -/
public theorem wellFormed_of_parse {source : String} {layout : Layout}
    (ok : parse source = .ok layout) : layout.WellFormed := by
  unfold parse at ok
  cases h : assemble source with
  | error e => rw [h] at ok; contradiction
  | ok row =>
    rw [h] at ok
    by_cases valid : row.WellFormed
    · simp [valid, bind, Except.bind, pure, Except.pure] at ok
      exact ok ▸ valid
    · simp [valid, bind, Except.bind, throw] at ok

/-- Each pane identity occurs at most once across tiled and floating panes. -/
public theorem nodup_of_parse {source : String} {layout : Layout}
    (ok : parse source = .ok layout) : (layout.panes.toList.map (·.id)).Nodup :=
  (wellFormed_of_parse ok).2.1

end Tmux.Layout
