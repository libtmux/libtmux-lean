# Check what a selection proves

If `rows.one` succeeds, you can recover the entire selected array from
that result. For a pane selection this also gives you the exact observed
title, size and parent window. Keep the observation if you need to
[resolve a target](architecture.md#select-one-pane) later. The pane may
have moved or closed by then.

## Use a theorem from another module

From a checkout with [Lean 4.37.1](../.github/CONTRIBUTING.md#set-up-lean),
build the optional proof module. No tmux executable or running server is
needed. The [program](../Examples/Proofs.lean) proves two general facts,
then runs the same title decoder on a string with a comma, a colon, a
multibyte character and a newline.

```console
$ lake --wfail build Tmux.Proofs
```

```console
$ lake env lean --run Examples/Proofs.lean
```

<!-- example Examples/Proofs.lean -->
```lean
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
```

The title spans two lines. The decoder removes only the framing bytes.

<!-- example Examples/Proofs.expected -->
```text
dev,:λ
wide
```

If the bytes are truncated, decoding fails. Inspect the field and byte
offset in the [decode error](../Tmux/Error.lean) before requesting a new
observation. Changing the input limits requires a new proof that the
complete record fits.

## Choose a law

Import [`Tmux.Proofs`](../Tmux/Proofs.lean) in your own file. Use
`#check Tmux.Selection.one_eq_ok_iff` in the editor to see the full type.

- [Identities](../Tmux/Proofs/Identity.lean) recover the spelling and kind
  of a parsed ID. Rendering and parsing round-trip IDs through the maximum
  unsigned 32-bit value.
- [Selection](../Tmux/Proofs/Selection.lean) preserves the observation
  through a filter. Membership requires an observed row and a true
  predicate. The `one?` equivalences also cover an empty array.
- [Queries](../Tmux/Proofs/Query.lean) preserve local results through
  normalization on the same snapshot. A [fresh fetch](queries.md) can see
  a different graph.
- [Normalization](../Tmux/Proofs/Normalize.lean) keeps the first encounter
  order of each identity and checks index coverage. If two rows with one
  identity disagree, assembly fails.
- [Snapshot assembly](../Tmux/Proofs/Snapshot.lean) preserves every window
  link, pane occurrence and client in input order on success. Parent
  references resolve and physical pane IDs are distinct. The four listings
  can still span multiple instants.
- [Layouts](../Tmux/Proofs/Layout.lean) expose a nonempty inventory of
  distinct IDs and valid pane rectangles on success. The theorem allows
  [floating panes](layouts.md) to overlap.

## Check the wire assumptions

[`Protocol.feed_chunks`](../Tmux/Proofs/Protocol.lean) accepts any division
of the same stream into chunks, including empty chunks. It preserves
partial rows, byte positions and failures. `decode_encodeRow` recovers
every byte and offset in one nonempty row of the declared width. The
decoder must have room for the row, its bytes and each payload. Decimal
lengths use at most twenty digits. Payloads may contain invalid UTF-8.

[`Format.decode_panes`](../Tmux/Proofs/Format.lean) and its session,
window and client counterparts check one modeled record per theorem.
Text is UTF-8. Numbers fit unsigned 32-bit fields. The parent and window
IDs must agree. The composition laws track which columns each decoder
reads. A real printer must still emit those values in that order and
preserve the lengths it measured. See the
[version-specific checks](compatibility.md) and
[native byte samples](../Tests/Wire.lean).

[`Command.argv_roundTrip`](../Tmux/Proofs/Arguments.lean) checks the model
of a trailing semicolon in an accepted argument vector.
`Control.encodeLine_roundTrip` checks the quoted octal words, spaces and
final newline of an accepted [control request](control.md). Neither law
models shell evaluation, the full tmux command parser or command success.

## Audit the assumptions

Run the [axiom audit](../scripts/README.md#check-the-package-offline) to list the
dependencies of the main laws and scan every theorem in the library.
The audit permits three axioms. [`propext`](https://lean-lang.org/doc/reference/4.37.1/The-Type-System/Propositions/#propext)
identifies equivalent propositions.
[`Classical.choice`](https://lean-lang.org/doc/reference/4.37.1/Axioms/#standard-axioms)
selects an element of a nonempty type.
[`Quot.sound`](https://lean-lang.org/doc/reference/4.37.1/The-Type-System/Quotients/#Quot___sound)
identifies related elements in a quotient.

The offline suite also feeds the audit a deliberately admitted proof and
checks that it fails for the expected reason.
