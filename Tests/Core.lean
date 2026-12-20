module

public import Tests.Check
import all Tmux.Scope
import all Tmux.Support.Native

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
  check (zero.isEmpty && zero.all (·.dead) && zero.noneMatch (·.active) && !zero.any (·.active))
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
      #["if", "-F", "1", "select-layout"], #["select-layout", "not a layout"],
      #["list-commands"], #["show-messages"]] do
    check (Internal.Native.prepare (.stable 8) cmd true matches .error (.invalid _))
      "unreviewed raw command"
  check (Internal.Native.prepare .minimum #["clear-history", "-H"] true matches
    .error (.unsupported ..)) "clear-history -H gated before 3.4"
  check (Internal.Native.prepare (.stable 7) #["respawn-pane", "-E"] true matches
    .error (.unsupported ..)) "respawn-pane -E gated before 3.8"
  check (Internal.Native.prepare (.stable 7) #["wait-for", "-F", "x", "ch"] true matches
    .error (.unsupported ..)) "wait-for -F gated before 3.8"
  check (Internal.Native.prepare .minimum #["send-keys", "-c", "tty", "a"] true matches
    .error (.unsupported ..)) "send-keys -c gated before 3.4"
  check (Internal.Native.prepare .minimum #["send-keys", "-N", "2", "-R", "a"] true).isOk
    "send-keys -N/-R reviewed on 3.3a"
  check (Internal.Native.prepare .minimum #["resize-pane", "-D", "-t", "%0", "2"] true).isOk
    "resize-pane reviewed on 3.3a"
  for cmd in [#["list-commands"], #["source-file", "/dev/null"], #["show-messages"],
      #["lsp", "-z"], #["if", "-F", "1", "select-layout"], #["display-message", "end;"]] do
    let prepared ← must (Internal.Native.prepareUnchecked (.stable 8) cmd)
    check (prepared == cmd) "unchecked prepare preserves words"
    check (Command.argv prepared).isOk "unchecked argv encoding"
  let escaped ← must (Internal.groupArgs #[← must (Internal.Native.prepareUnchecked (.stable 8)
    #["display-message", "end;"])])
  check (escaped == #["display-message", "end\\;"]) "unchecked trailing semicolon escaped"
  for bad in [#[], #[""], #["", "-t", "$0"], #["-C", "attach-session"],
      #["-S", "/tmp/other", "list-commands"], #["list-commands\n"],
      #["list-commands\x00"], #["list-commands", "a\x00b"]] do
    check (Internal.Native.prepareUnchecked (.stable 8) bad matches .error (.invalid _))
      "unchecked rejects invalid argv"
  check (Internal.Native.prepareUnchecked ⟨3, 7, .rc (some 1)⟩ #["list-commands"] matches
    .error (.unsupportedVersion _)) "unchecked rejects prerelease version"
  check ((Key.named "C-x").token == "C-x" && (Key.f12).token == "F12" &&
    (← must (Key.withCtrl .left)).token == "C-Left" &&
    (← must (Key.withAlt .enter)).token == "M-Enter" &&
    (← must (Key.withShift .tab)).token == "S-Tab" &&
    (Key.withCtrl .ctrlC).toOption.isNone &&
    (Key.checked "bad key").toOption.isNone) "open Key tokens and modifiers"
  let semiKeys ← must (Command.sendKeys ⟨0⟩ #[Key.named ";"])
  check ((← must (Internal.groupArgs #[semiKeys.words])).back? == some "\\;")
    "Key.named semicolon escaped"
  check ((Hook.named "pane-exited").token == "pane-exited" &&
    (Hook.checked "bad[0]").toOption.isNone &&
    (Hook.checked "-g").toOption.isNone) "open Hook names"
  check (OptionKey.historyLimit.token == "history-limit" &&
    (OptionKey.user "custom").token == "@custom" &&
    (OptionKey.user "my.opt").token == "@my.opt" &&
    (OptionKey.checked "@").toOption.isNone &&
    (OptionKey.checked "a@b").toOption.isNone &&
    (OptionKey.checked "-g").toOption.isNone) "open OptionKey names"
  let customSchema : Format.Schema .panes (String × Nat) :=
    Prod.mk <$> Format.stringField (.ofString "@tag") <*> Format.natField (.ofString "pane_pid")
  check (customSchema.render == "#{n:@tag}:#{@tag},#{n:pane_pid}:#{pane_pid},")
    "open counted FORMAT rendering"
  check ((customSchema.decode "2:ok,3:123,\n".toUTF8).toOption == some #[("ok", 123)])
    "open counted FORMAT decoding"
  let rawBytes := ByteArray.mk #[255, 128]
  check (((Format.bytesField (k := .panes) (.ofString "@raw")).decode
    ("2:".toUTF8 ++ rawBytes ++ ",\n".toUTF8)).toOption == some #[rawBytes])
    "open bytesField preserves non-UTF8"
  check (((Format.boolField (k := .panes) (.ofString "pane_dead")).decode
    "1:1,\n".toUTF8).toOption == some #[true]) "open boolField"
  check ((Format.FieldName.checked "bad{name").toOption.isNone &&
    (Format.FieldName.checked "a:b").toOption.isNone &&
    (Format.FieldName.checked "-x").toOption.isNone &&
    (Format.FieldName.checked "@").toOption.isNone) "invalid Format FieldName rejected"
  check (Internal.Native.prepare (.stable 7) #["load-buffer", "-b", "a\\b", "/tmp/x"] true
    matches .error (.unsupported ..)) "load-buffer backslash guard on 3.7+"
  check (Command.respawnPane ⟨0⟩ { directory := some "" }).toOption.isNone "empty respawn dir"
  check (Command.pipePane ⟨0⟩ (some "")).toOption.isNone "empty pipe command"
  check ((Command.clearHistory ⟨0⟩).words == #["clear-history", "-t", "%0"]) "clearHistory cmd"
  check ((Command.resizePane ⟨0⟩ .up (.ofNat 3)).words == #["resize-pane", "-t", "%0", "-U", "3"])
    "resizePane cmd"
  let envSession ← must (Command.newSession { name := "env", env := #[("FOO", "bar")] })
  check (envSession.words.contains "-e" && envSession.words.contains "FOO=bar")
    "session -e environment encoding"
  check (Command.newSession { name := "env", env := #[("A=B", "1")] }).toOption.isNone
    "invalid env key rejected"
  let lower ← must (Internal.Native.prepare .minimum #["pasteb", "-db", "exact"] true)
  check (lower[0]? == some "paste-buffer") "named paste-and-delete on 3.3a"
  let progress ← must (Command.splitPane ⟨0⟩ { size := .percent (Percent.ofNat 40) })
  check (progress.words.contains "-l" && progress.words.contains "40%" &&
    !progress.words.contains "-p") "portable split encoding"
  let dirSession ← must (Command.newSession { name := "ws", directory := some "/tmp" })
  check (dirSession.words.contains "-c" && dirSession.words.contains "/tmp")
    "session -c directory"
  check ((Command.createdSessionIds "$1:@2:%3\n".toUTF8).toOption ==
    some ⟨⟨1⟩, ⟨2⟩, ⟨3⟩⟩) "createdSessionIds codec"
  check ((Command.createdWindowIds "@4:%5\n".toUTF8).toOption ==
    some ⟨⟨4⟩, ⟨5⟩⟩) "createdWindowIds codec"
  let dirWin ← must (Command.newWindow ⟨0⟩ { directory := some "/tmp" })
  check (dirWin.words.contains "-c" && dirWin.words.contains "/tmp") "window -c directory"
  let dirSplit ← must (Command.splitPane ⟨0⟩ { directory := some "/tmp" })
  check (dirSplit.words.contains "-c" && dirSplit.words.contains "/tmp") "split -c directory"
  let popup ← must (Command.displayPopup (some ⟨0⟩) {
    client := some "/dev/pts/1", title := some "pop", directory := some "/tmp",
    width := some (.ofNat 40), height := some (.ofNat 10),
    borderless := true, command := .shell "true" })
  check (popup.words[0]? == some "display-popup" && popup.words.contains "-c" &&
    popup.words.contains "/dev/pts/1" && popup.words.contains "-T" &&
    popup.words.contains "-d" && popup.words.contains "-B" && popup.words.contains "-w" &&
    popup.words.contains "-h") "displayPopup encoding"
  let closePop ← must (Command.displayPopup (some ⟨0⟩) {
    client := some "/dev/pts/1", closeExisting := true })
  check (closePop.words.contains "-C" && closePop.words.contains "-c") "displayPopup -C"
  check (Command.displayPopup none { title := some "bad\ntitle" }).toOption.isNone
    "invalid popup title rejected"
  check (Command.displayPopup none { client := some "" }).toOption.isNone
    "empty popup client rejected"
  check ((Endpoint.parseTmuxEnv "/tmp/tmux-1000/default,123,0").map (·.path.toString) ==
    some "/tmp/tmux-1000/default") "parseTmuxEnv valid"
  check ((Endpoint.parseTmuxEnv "/tmp/a,b/sock,123,0").map (·.path.toString) ==
    some "/tmp/a,b/sock") "parseTmuxEnv preserves comma in path"
  check (Endpoint.parseTmuxEnv "/tmp/onlyone,123" |>.isNone) "parseTmuxEnv missing session field"
  check (Endpoint.parseTmuxEnv "" |>.isNone) "parseTmuxEnv empty"
  check (Endpoint.parseTmuxEnv "relative/sock,1,0" |>.isNone) "parseTmuxEnv relative"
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
  let sentinel := "@lt-test-1\n".toUTF8
  let advCell := sentinel ++ "line2".toUTF8
  let encodedSection :=
    Protocol.encodeRow ["%0".toUTF8.data.toList, advCell.data.toList] ++
    sentinel.data.toList ++ "rest\n".toUTF8.data.toList
  let (secRows, secRest) ← must ((Protocol.decodeUntil #["id", "title"] sentinel
    ⟨encodedSection.toArray⟩).mapError Error.decode)
  check (secRows.size == 1 && secRest == "rest\n".toUTF8 &&
    (secRows[0]?.bind (·[1]?) |>.map (·.bytes)) == some advCell)
    "decodeUntil preserves sentinel payload inside cell"
  let (emptyRows, emptyRest) ← must ((Protocol.decodeUntil #["id"] sentinel
    (sentinel ++ "tail".toUTF8)).mapError Error.decode)
  check (emptyRows.isEmpty && emptyRest == "tail".toUTF8) "decodeUntil empty section"
  check ((Protocol.decodeUntil #["id"] sentinel "no-boundary".toUTF8).isOk == false)
    "decodeUntil rejects missing sentinel"
  let req : ConnectOptions := { endpoint := ⟨"/tmp/s"⟩ }
  let direct : ConnectOptions := { req with pinPolicy := .fallbackDirect }
  check (req.pinPolicy == .require && direct.pinPolicy == .fallbackDirect &&
    req.pinPolicy != direct.pinPolicy) "PinPolicy variants"
  let limit := if System.Platform.isOSX then 104 else 108
  let fits := "/" ++ String.ofList (List.replicate (limit - 2) 'x')
  let almostRes ← (withConnection {
    endpoint := ⟨fits⟩, executable := "missing-tmux" } fun _ => pure ()).toBaseIO
  check (almostRes matches .error (.launch "-V" _))
    "socket path just below platform max reaches executable check"
  let tooLong := "/" ++ String.ofList (List.replicate (limit - 1) 'x')
  let maxRes ← (withConnection {
    endpoint := ⟨tooLong⟩, executable := "missing-tmux" } fun _ => pure ()).toBaseIO
  check (maxRes matches .error (.invalid _)) "socket path limit enforces platform max"
  for mode in [RemainOnExit.off, .on, .failed, .key, .failedKey] do
    let enc := OptionKey.remainOnExit.encode mode
    check ((OptionKey.remainOnExit.decode enc).toOption == some mode)
      s!"RemainOnExit round-trip {enc}"
  check (OptionKey.remainOnExit.decode "bogus").toOption.isNone "RemainOnExit rejects bogus"
  let v33a : Version := ⟨3, 3, .stable (some 'a')⟩
  check (Internal.Native.prepare v33a #["set-option", "-p", "p", "on"]).isOk
    "short option prefix not misclassified as pane-border-style"
  check (Internal.Native.prepare v33a
    #["set-option", "-p", "pane-border-status", "top"]).isOk
    "pane-border-status not misclassified as pane-border-style"
  check (!(Internal.Native.prepare v33a
    #["set-option", "-p", "pane-border-style", "fg=red"]).isOk)
    "pane-border-style rejected before 3.7"

end Tests
