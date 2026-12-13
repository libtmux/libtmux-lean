import Tmux.Proofs

/-! Recover the selected rows from a successful lookup and decode a title. -/

open Tmux

/-- An exact match accounts for every row in this selection. -/
theorem selectedRows (rows : Selection Pane) (p : Pane)
    (found : rows.one = .ok p) : rows.toArray = #[p] :=
  (rows.one_eq_ok_iff p).mp found

/-- A complete, bounded title survives the modeled FORMAT printer. -/
theorem titleSurvives (title : String) (bounds : Protocol.Bounds)
    (fits : Format.Fits [title] bounds) :
    Format.paneTitle.decode (Format.wireRow [title]) bounds = .ok #[title] :=
  Format.decode_paneTitle title fits

/-- Check an embedded newline and print the two lines without any tmux IO. -/
def main : IO Unit := do
  let bytes := Format.wireRow ["dev,:λ\nwide"]
  let .ok #[title] := Format.paneTitle.decode bytes
    | throw (IO.userError "expected one title")
  IO.println title
