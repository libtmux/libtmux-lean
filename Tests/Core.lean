module

public import Tests.Check

/-! The fast suite runs without an installed tmux. -/

open Tmux
namespace Tests

/-- Order stable, patched and prerelease clients and reject malformed release text. -/
private def versions : Suite Unit := do
  let ordered := ["next-3.7", "3.7-rc", "3.7-rc2", "3.7-rc12", "3.7", "3.7a", "3.10"]
  for (x, y) in ordered.zip ordered.tail do
    let some a := Version.parse? x | throw (IO.userError x)
    let some b := Version.parse? y | throw (IO.userError y)
    check (b.atLeast a && !a.atLeast b) s!"{x} precedes {y}"
  for bad in ["", "3", "3.7a-rc", "03.4", "3.04", "3.3a!", "3.a", "3.7-rc0", "3.7aa",
      "next-3.7a", "3.7\n", "3.7-rc1a", "3.3.0"] do
    check (Version.parse? bad).isNone s!"invalid version {bad}"
  for v in ["3.3", "next-4.1", "3.7-rc2"] do
    check ((Version.parse? v).any (·.qualify.toOption.isNone)) s!"reject {v}"
  check (Version.minimum.qualify.isOk) "3.3a floor"
  for x in ["", "1", "%01", "%-1", "%1a", "%1\n", "@1", "%4294967296", "%1_2"] do
    check (Id.parse? .pane x).isNone s!"bad ID {x}"
  check (Id.parse? .pane "%4294967295" == some ⟨4294967295⟩) "uint32 maximum"

/-- Split native records at byte boundaries and check strict decoding and error locations. -/
private def framing : Suite Unit := do
  let schema := Prod.mk <$> Format.paneId <*> Format.paneTitle
  check (schema.render == "#{n:pane_id}:#{pane_id},#{n:pane_title}:#{pane_title},") "FORMAT order"
  for title in ["", "123", "拡張", "tab\tand\nnewline\n", "#{literal},:\\\""] do
    let bs := s!"2:%7,{title.utf8ByteSize}:{title},\n".toUTF8
    check ((schema.decode bs).toOption == some #[(⟨7⟩, title)]) "schema round trip"
    for i in [:bs.size + 1] do
      let first := Protocol.feed schema.fields {} (.ok {}) (bs.extract 0 i)
      let endState := Protocol.feed schema.fields {} first (bs.extract i bs.size)
      let some state := endState.toOption | throw (IO.userError "split record")
      let some rows := (Protocol.finish schema.fields state).toOption
        | throw (IO.userError "split EOF")
      check ((rows[0]?.bind (·[1]?)).map (·.bytes) == some title.toUTF8) s!"cut at byte {i}"
  for bad in ["1:x", ":,", "01:a,\n", "1:a;\n", "2:a,\n", "0:,\r\n", "3:x\\ry,\n",
      "1:a,\n!", "1000000000:", "0:,,\n"] do
    check (Protocol.decode #["title"] bad.toUTF8).toOption.isNone s!"invalid frame {bad}"
  let invalid := "1:".toUTF8 ++ ByteArray.mk #[255, 44, 10]
  check (Protocol.decode #["bytes"] invalid).isOk "raw invalid UTF-8"
  check (Format.paneTitle.decode invalid).toOption.isNone "reject invalid text"
  check (Format.paneWidth.decode "0:,\n".toUTF8).toOption.isNone "empty number"
  check (Format.paneActive.decode "1:2,\n".toUTF8).toOption.isNone "non-boolean"
  check (Protocol.decode #["f"] "2:ab,\n".toUTF8 {field := 1}).toOption.isNone "field limit"
  check (Protocol.decode #["f"] "1:a,\n".toUTF8 {rows := 0}).toOption.isNone "row limit"
  check (Protocol.decode #["f"] "1:a,\n".toUTF8 {bytes := 4}).toOption.isNone "wire limit"
  let pureSchema := pure (· ++ "-ok") <*> Format.paneTitle
  check (pureSchema.validate .minimum).isOk "applicative non-empty schema"
  check ((pureSchema.decode "2:hi,\n".toUTF8).toOption == some #["hi-ok"])
    "applicative schema decode"
  check ((pure (1 : Nat) : Format.Schema .panes Nat).validate .minimum).toOption.isNone
    "empty pure schema rejected"
  check ((pure (1 : Nat) : Format.Schema .panes Nat).decode "\n".toUTF8).toOption.isNone
    "empty pure schema decode rejected"

/-- A shared window under two sessions and a second physical pane. -/
public def fixture : Listings :=
  let a : WindowLink := ⟨⟨0⟩, ⟨4⟩, 0, true⟩
  let b : WindowLink := ⟨⟨1⟩, ⟨5⟩, 0, true⟩
  let c : WindowLink := ⟨⟨1⟩, ⟨4⟩, 2, false⟩
  let w : Window := ⟨⟨4⟩, "tools", 180, 30⟩
  let p : Pane := ⟨⟨4⟩, ⟨4⟩, "dev", 180, 30, true, false⟩
  ⟨#[⟨⟨0⟩, "dev"⟩, ⟨⟨1⟩, "guest"⟩], #[(a, w), (b, ⟨⟨5⟩, "guest", 80, 20⟩), (c, w)],
    #[⟨a, p⟩, ⟨b, ⟨⟨5⟩, ⟨5⟩, "log", 80, 20, true, false⟩⟩, ⟨c, p⟩], #[]⟩

/-- Check physical identity and selection against a hand-built linked window. -/
private def graph : Suite Unit := do
  let s ← must (Snapshot.ofListings fixture)
  check (s.panes.size == 2 && s.paneOccurrences.size == 3) "physical and contextual counts"
  check ((s.windowLinksIn ⟨1⟩).size == 2 && (s.windowsLinkedTo ⟨1⟩).size == 2) "links"
  check ((s.windowLinksFor ⟨4⟩).size == 2) "window reverse links"
  check ((s.sessionsContaining ⟨4⟩).size == 2) "reverse link"
  check ((s.panesIn ⟨4⟩).size == 1) "pane membership"
  check ((s.findSession? ⟨0⟩).map (·.name) == some "dev") "findSession?"
  check ((s.findWindow? ⟨4⟩).map (·.name) == some "tools") "findWindow?"
  let mut ids := #[]
  for p in s.panes do ids := ids.push p.id.value
  check (ids == #[4, 5]) "Selection ForIn"
  check ((s.panes[0]?.map (·.id.value)) == some 4 && (s.panes.map (·.id.value)).toArray == #[4, 5])
    "Selection GetElem? and map"
  check (s.panes.iter.toList.map (·.id.value) == [4,5]) "ordered iteration"
  check (s.panes.first?.map (·.title) == some "dev") "first row"
  let zero := s.panes.filter (fun _ => false)
  check (zero.one matches .error .empty) "empty one"
  check (zero.one? matches .ok none) "empty one?"
  check (zero.isEmpty && zero.all (·.dead) && zero.none (·.active) && !zero.any (·.active))
    "vacuous truth"
  let one := s.panes.filter (fun p => p.active && decide (p.width ≥ 100))
  check (one.one matches .ok { title := "dev", .. }) "singleton"
  check (one.one? matches .ok (some _)) "optional singleton"
  check (s.panes.one matches .error (.many 2)) "multiple"
  check (s.panes.one? matches .error ⟨2⟩) "optional multiple"
  check (Snapshot.ofListings { fixture with panes := fixture.panes.pop }).toOption.isNone
    "lost link"
  check (Snapshot.ofListings { fixture with windows := fixture.windows.pop }).toOption.isNone
    "bad slot"
  let conflict := fixture.panes.map fun o =>
    if o.link.index == 2 then { o with pane := { o.pane with width := 5 } } else o
  check (Snapshot.ofListings { fixture with panes := conflict }).toOption.isNone
    "conflicting duplicates"
  let moved := fixture.panes.map fun o =>
    if o.link.index == 2 then { o with link := { o.link with index := 7 } } else o
  check (Snapshot.ofListings { fixture with panes := moved } matches
    .error (.observation "pane link changed")) "renumbered slot between reads"
  let duplicate := fixture.windows.map fun (link, window) =>
    ({ link with index := 0 }, window)
  check (Snapshot.ofListings { fixture with windows := duplicate } matches
    .error (.observation "duplicate window slot")) "index reused within a session"
  let attached : AttachedClient := ⟨"control", 1234, some ⟨7⟩⟩
  check (Snapshot.ofListings { fixture with clients := #[attached] } matches
    .error (.observation "unknown client session")) "missing client session"
  let clients := #[{ attached with sessionId := none }, ⟨"tty", 1235, some ⟨1⟩⟩]
  let withClients ← must (Snapshot.ofListings { fixture with clients })
  check (withClients.attachedClients.toArray == clients) "client order and genuine absence"
  check ((withClients.clientsIn ⟨1⟩).size == 1 && (withClients.clientsIn ⟨0⟩).isEmpty)
    "clientsIn reverse index"

/-- Exercise pure contracts and negative cases. -/
public def core : Suite Unit := do
  versions
  framing
  graph
  check (Command.title "a\nb").toOption.isNone "multiline title"
  check (Command.argv #["arg\x00tail"]).toOption.isNone "NUL"
  check (Command.escape "end;" == "end\\;") "literal semicolon"
  check (Program.checked "/bin/cat" #[]).toOption.isNone "ambiguous argv"
  check (Program.checked "" #["-u"]).toOption.isNone "empty executable"
  check (Cells.checked 0).toOption.isNone "zero cell count"
  for n in [0, 1, 40, 99, 100, 1000] do
    check ((Percent.checked n).isOk == (n > 0 && n < 100)) "split percentage"
  for arg in ["", "bad\\", "a\tb", "\"bad", "a b", "\\400", "\\8", "\\z", "'a'b'"] do
    check (!(Protocol.argument arg.toUTF8).isOk) s!"bad argument {repr arg}"
  for cmd in [#[], #[""], #["s"], #["set-"], #["-C", "attach-session"],
      #["source-file", "/dev/null"], #["lsp", "-F"], #["lsp", "-z"],
      #["if", "-F", "1", "select-layout"], #["select-layout", "not a layout"]] do
    check (!(Internal.Native.prepare (.stable 8) cmd true).isOk) "unreviewed raw command"
  let lower ← must (Internal.Native.prepare .minimum #["pasteb", "-db", "exact"] true)
  check (lower[0]? == some "paste-buffer") "named paste-and-delete on 3.3a"
  let progress ← must (Command.splitPane ⟨0⟩ { size := .percent (Percent.ofNat 40) })
  check (progress.words.contains "-l" && progress.words.contains "40%" &&
    !progress.words.contains "-p") "portable split encoding"
  let s ← must (Snapshot.ofListings fixture)
  let zero := s.panes.filter (fun _ => false)
  let singleton := s.panes.filter (fun p => p.active && decide (p.width ≥ 100))
  check ((← singleton.oneIO.toBaseIO) matches .ok { title := "dev", .. }) "oneIO ok"
  rejects zero.oneIO (· matches .selection .empty) "oneIO empty"
  rejects s.panes.oneIO (· matches .selection (.many 2)) "oneIO many"
  check ((← singleton.oneIO?.toBaseIO) matches .ok (some _)) "oneIO? ok"
  check ((← zero.oneIO?.toBaseIO) matches .ok none) "oneIO? none"
  rejects s.panes.oneIO? (· matches .selection (.many 2)) "oneIO? many"
  rejects (do let _ : Nat ← (Except.error (.invalid "boom") : Except Error Nat); pure ())
    (· matches .invalid "boom") "lift Except Error"
  rejects (do let _ : Nat ← (Except.error .empty : Except CardinalityError Nat); pure ())
    (· matches .selection .empty) "lift Except CardinalityError"
  rejects (do let _ : Nat ← (Except.error ⟨2⟩ : Except TooMany Nat); pure ())
    (· matches .selection (.many 2)) "lift Except TooMany"

end Tests
