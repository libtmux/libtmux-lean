module

public import Tmux.Error

/-! Exact tmux release tokens. A client's version can differ from its daemon's. -/

public section
namespace Tmux

/-- The release stage within a numeric major/minor pair. -/
inductive Release where
  /-- Development snapshot. -/
  | next
  /-- Unnumbered or numbered release candidate. -/
  | rc (number : Option Nat)
  /-- Stable release with an optional lowercase patch letter. -/
  | stable (patch : Option Char)
deriving Repr, DecidableEq, Ord

/-- Parsed tmux version, ordered numerically and then by stage and patch. -/
structure Version where
  /-- Major component. -/
  major : Nat
  /-- Minor component. -/
  minor : Nat
  /-- Development, candidate or stable. -/
  release : Release := .stable none
deriving Repr, DecidableEq, Ord

namespace Version

/--
Preserve the release candidate, patch or development marker in diagnostics and generated claims.
-/
instance : ToString Version where
  toString v :=
    let s := s!"{v.major}.{v.minor}"
    match v.release with
    | .next => "next-" ++ s
    | .rc n => s ++ "-rc" ++ (n.map toString).getD ""
    | .stable c => s ++ (c.map toString).getD ""

/-- Parse an exact canonical version token, preserving every suffix. -/
def parse? (s : String) : Option Version := do
  guard (s.utf8ByteSize ≤ 64)
  let dev := s.startsWith "next-"
  let [a, b] := (if dev then (s.drop 5).toString else s).splitOn "." | none
  let major ← a.toNat?
  let digits := b.takeWhile Char.isDigit
  let minor ← digits.toString.toNat?
  let rest := (b.drop digits.utf8ByteSize).toString
  let release ← if dev then pure Release.next
    else if rest == "" then pure (.stable none)
    else if rest == "-rc" then pure (.rc none)
    else if rest.startsWith "-rc" then do
      let n ← (rest.drop 3).toString.toNat?
      guard (n > 0)
      pure (.rc (some n))
    else do
      let [c] := rest.toList | none
      guard (c.isLower)
      pure (.stable (some c))
  let v : Version := ⟨major, minor, release⟩
  guard (toString v == s)
  return v

/-- Stable version without a patch suffix. -/
def stable (minor : Nat) : Version := { major := 3, minor }

/-- First supported stable daemon and server starter. -/
def minimum : Version := ⟨3, 3, .stable (some 'a')⟩

/-- Compare full versions including prerelease stage and patch. -/
def atLeast (v threshold : Version) : Bool := compare v threshold != .lt

/-- Refuse development snapshots, prereleases and pre-3.3a servers. -/
def qualify (v : Version) : Except Error Unit := do
  unless (v.release matches .stable _) && v.atLeast minimum do
    throw (.unsupportedVersion (toString v))

end Version
end Tmux
