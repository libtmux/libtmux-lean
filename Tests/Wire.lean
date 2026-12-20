module

public import Tests.Scenario

/-! Independent native printer samples. The expected bytes never use the library encoder. -/

open Tmux
namespace Tests

/-- Exercise separators, control bytes, quoting, multibyte characters and trailing newlines. -/
private def corpus : List String :=
  ["", "\t", "\n", "\n1:\n,\n", "x\ry", "a\x1bb", "\x07", "~", "~path", "\"", "'", "\\",
   "\\n", "#", " ", ";", "final;", "\\;", "#{pane_id}", "#{x} \"quoted\" \\ end\na\tb\n",
   "🍵,中文 é", "$$ %%", "a\x01b", "field:1,2,data|", "line\n\n", "a,:\n\tb", "\x08", "\x0b",
   "\x0c", "\"quoted\"", "~foo bar", "‘x’"]

/-- Use native output for each sample to expose printer transformations and escape differences. -/
private def samples (c : Connection) : Scenario Unit := do
  let v := c.daemon.version
  let transforming := v.atLeast (.stable 4) && !v.atLeast (.stable 6)
  for value in corpus do
    let _ ← c.raw #["set", "-g", "--", "@sample", value]
    let wire := (← c.raw #["lsp", "-a", "-F", "#{n:@sample}:#{@sample},"]).stdout
    let expected := (toString value.utf8ByteSize ++ ":" ++ value ++ ",\n").toUTF8
    let rows := Format.paneTitle.decode wire
    let transformed := transforming &&
      value.toList.any (fun x => x.toNat < 32 && x != '\n' && x != '\t')
    if transformed then
      verify (wire != expected && !rows.isOk) s!"accepted transformed data {repr value}"
    else
      verify (wire == expected && rows.toOption == some #[value]) s!"frame {repr value}"
      verify (!(Format.paneTitle.decode (wire.extract 0 (wire.size - 1))).isOk)
        "accepted truncated native frame"
    if v.atLeast (.stable 7) then
      let printed := (← c.raw #["lsp", "-F", "#{q/a:@sample}"]).stdout
      let escaped ← TmuxIO.ofExcept (Internal.printed printed)
      verify (!escaped.data.contains 10 && !escaped.data.contains 9) "unescaped separator"
      verify ((Protocol.argument escaped).toOption == some value.toUTF8)
        s!"argument {repr value} escaped to {repr (String.fromUTF8? escaped)}"

/-- Inspect pane coordinates after applying each mirrored layout at its release boundary. -/
private def mirrored (c : Connection) : Scenario Unit := do
  let graph ← c.snapshot
  let window ← c.windowRef graph ⟨0⟩
  let p ← c.paneRef graph ⟨0⟩
  let _ ← c.splitPane p { placement := .right, command := cat }
  for (layout, f) in [(NamedLayout.mainHorizontalMirrored, "pane_top"),
      (.mainVerticalMirrored, "pane_left")] do
    if c.supports .mirroredLayout then
      c.selectLayout window layout
      let fmt := "#{pane_id}:#{" ++ f ++ "}"
      let result ← c.raw #["lsp", "-t", window.id.render, "-F", fmt]
      let positions ← TmuxIO.ofExcept (Internal.text "positions" result.stdout)
      let lines := positions.splitOn "\n"
      verify (lines.contains "%1:0" && !lines.contains "%0:0" &&
        lines.any (·.startsWith "%0:")) "mirrored main pane geometry"
    else
      refused c (c.selectLayout window layout) (.capability .mirroredLayout)
      refused c (c.raw #["selectl", "-t@0", layout.token]) (.capability .mirroredLayout)

/-- Compare counted fields and escaped arguments against a version-specific native corpus. -/
public def wire : Suite Unit := do
  scenario samples
  scenario mirrored

end Tests
