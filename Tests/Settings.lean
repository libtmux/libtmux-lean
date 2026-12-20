module

public import Tests.Scenario

/-! Verify scope, inheritance and rollback boundaries on private daemons. -/

open Tmux
namespace Tests

/-- Read names with a native listing independent of the buffer commands under test. -/
private def names (c : Connection) : TmuxIO (List String) := do
  let output ← c.raw #["list-buffers", "-F", "#{buffer_name}"]
  let some text := String.fromUTF8? output.stdout | throw (.protocol "buffer names")
  return (text.splitOn "\n").filter (!·.isEmpty)

/-- An empty native write can leave old text available for the next paste. -/
private def emptyWrites (c : Connection) (p : PaneRef) : Scenario Unit := do
  let before ← c.clientCount
  for name in ["fresh", "sentinel"] do
    verify ((← (c.setBuffer name "").toBaseIO) matches .error (.invalid _))
      s!"empty write accepted for {name}"
  let report ← c.pasteTextReport p ""
  verify ((report.body matches .error (.invalid _)) && report.cleanup.isEmpty)
    "empty paste reached staging"
  let batch := #[#["setb", "-b", "other", "first"], #["setb", "-bsentinel", "--", ""]]
  verify ((← (c.rawBatch batch).toBaseIO) matches .error (.invalid _))
    "an empty write slipped through batch validation"
  verify ((← c.clientCount) == before) "empty buffer launched a client"
  verify ((← names c) == ["sentinel"]) "empty buffer changed the namespace"
  verify ((← c.raw #["show-buffer", "-b", "sentinel"]).stdout == "keep".toUTF8)
    "empty buffer changed existing bytes"

/-- tmux 3.7 started escaping backslashes when storing a name, but looks up sources verbatim. -/
private def bufferNames (c : Connection) : Scenario Unit := do
  let dest := "work\\path"
  if c.daemon.version.atLeast (.stable 7) then
    c.setBuffer "source" "keep"
    let feature : UnsupportedFeature := .native .literalBufferName
    refused c (c.setBuffer dest "data") feature
    refused c (c.renameBuffer "source" dest) feature
    refused c (c.raw #["setb", "-ab" ++ dest, "data"]) feature
    refused c (c.rawBatch #[#["setb", "-b", "first", "partial"],
      #["setb", "-bsource", "-n" ++ dest]]) feature
    verify ((← names c) == ["source"]) "unexpected buffer or partial batch"
    -- An observed name is still a valid source. The daemon should report its absence.
    verify ((← (c.renameBuffer dest "safe").toBaseIO) matches .error (.command ..))
      "refused a literal source lookup"
  else
    c.setBuffer dest "data"
    verify ((← names c) == [dest]) "literal buffer name changed"
    if c.supports .renameBuffer then
      c.renameBuffer dest "new\\name"
      verify ((← names c) == ["new\\name"]) "literal buffer rename changed"

/-- Check explicit deletion and staging cleanup without disturbing an unrelated buffer. -/
private def buffers (c : Connection) : Scenario Unit := do
  let p ← initialPane c
  c.setBuffer "sentinel" "keep"
  emptyWrites c p
  if c.supports .deleteNamed then
    verify ((← (c.deleteBuffer "absent").toBaseIO) matches .error (.command ..))
      "missing delete"
    verify ((← names c) == ["sentinel"]) "deleted the wrong buffer"
    verify ((← (c.renameBuffer "absent" "other").toBaseIO) matches .error (.command ..))
      "missing rename"
    verify ((← names c) == ["sentinel"]) "renamed the wrong buffer"
    c.renameBuffer "sentinel" "updated"
    verify ((← names c) == ["updated"]) "named rename"
    c.deleteBuffer "updated"
    verify ((← names c).isEmpty) "named delete"
    c.setBuffer "sentinel" "keep"
    c.pasteText p "pasted"
    let _ ← c.waitForText p "pasted"
    verify ((← names c) == ["sentinel"]) "temporary buffer cleanup"
    let doomed ← c.splitPane p { command := cat }
    c.killPane doomed
    let failed ← c.pasteTextReport doomed "never"
    verify (failed.cleanup.isEmpty && !failed.body.isOk) "aborted paste cleanup"
    verify ((← names c) == ["sentinel"]) "temporary buffer leaked after failure"
  else
    refused c (c.deleteBuffer "absent") (.capability .deleteNamed)
    refused c (c.renameBuffer "absent" "other") (.capability .renameBuffer)
    refused c (c.pasteText p "never") (.capability .deleteNamed)
    refused c (c.raw #["deleteb", "-babsent"]) (.capability .deleteNamed)
    refused c (c.raw #["setb", "-babsent", "-nother"]) (.capability .renameBuffer)
    refused c (c.rawBatch #[#["setb", "-b", "created", "bad"],
      #["delete-b", "-babsent"]]) (.capability .deleteNamed)
    verify ((← names c) == ["sentinel"]) "preflight after staging"
  c.pasteBuffer p "sentinel" true
  let _ ← c.waitForText p "keep"
  verify ((← names c).isEmpty) "explicit named paste and delete"

/-- Compare local, inherited, empty and unset options on their actual targets. -/
private def settings (c : Connection) : Scenario Unit := do
  let s ← c.snapshot
  let session ← c.sessionRef s ⟨0⟩
  let w ← c.windowRef s ⟨0⟩
  let p ← c.paneRef s ⟨0⟩
  let user : OptionKey String := .user "lean"
  c.setOption .globalSession user "inherited"
  verify ((← c.getOption (.session session) user) == none) "absent local"
  verify ((← c.getOption (.session session) user true) == some "inherited") "inheritance"
  c.setOption (.session session) user ""
  verify ((← c.getOption (.session session) user) == some "") "local empty"
  c.setOption (.session session) user "-a"
  c.setOption (.session session) user "b;" true
  verify ((← c.getOption (.session session) user) == some "-ab;") "append literal"
  c.unsetOption (.session session) user
  verify ((← c.getOption (.session session) user true) == some "inherited") "restored inheritance"
  c.setOption .globalWindow user "global"
  c.setOption (.window w) user "local"
  verify ((← c.getOption (.window w) user) == some "local") "local window option"
  verify ((← c.getOption .globalWindow user) == some "global") "global window option"
  c.setOption .globalSession .mouse true
  verify ((← c.getOption .globalSession .mouse) == some true) "typed bool option"
  c.setOption .globalSession .mouse false
  verify ((← c.getOption .globalSession .mouse) == some false) "typed bool option off"
  c.setOption .globalSession .remainOnExit .failed
  verify ((← c.getOption .globalSession .remainOnExit) == some .failed) "typed remain-on-exit"
  c.setOption .globalSession .status .two
  verify ((← c.getOption .globalSession .status) == some .two) "typed status mode"
  c.setOption .globalSession .statusPosition .top
  verify ((← c.getOption .globalSession .statusPosition) == some .top) "typed status position"
  c.setOption .globalWindow .modeKeys .vi
  verify ((← c.getOption .globalWindow .modeKeys) == some .vi) "typed mode-keys"
  c.setOption .globalSession .historyLimit 4096
  verify ((← c.getOption .globalSession .historyLimit) == some 4096) "typed nat option"
  let second ← c.splitPane p { command := cat }
  for border in [OptionKey.paneBorderStyle, OptionKey.paneActiveBorderStyle] do
    let before ← c.getOption (.window w) border true
    if c.supports .paneBorder then
      c.setOption (.pane p) border "fg=red"
      verify ((← c.getOption (.pane p) border) == some "fg=red") "pane style"
      verify ((← c.getOption (.pane second) border true) == before) "sibling style"
      c.unsetOption (.pane p) border
    else
      refused c (c.setOption (.pane p) border "fg=red") (.capability .paneBorder)
      refused c (c.raw #["set", "-pt%0", border.token, "fg=red"]) (.capability .paneBorder)
    verify ((← c.getOption (.window w) border true) == before) "window default changed"

/-- Invoke a sparse hook and distinguish an empty local override from an absent one. -/
private def hooks (c : Connection) : Scenario Unit := do
  let s ← c.snapshot
  let session ← c.sessionRef s ⟨0⟩
  let p ← c.paneRef s ⟨0⟩
  let other ← c.splitPane p { command := cat }
  let key : OptionKey String := .user "fired"
  let event := Hook.afterSelectPane
  let scope := HookScope.session session
  c.setHook .global event "set-option -g @fired inherited" (.slot 21)
  verify ((← c.getHooks scope event).isNone) "unexpected local hook"
  c.selectPane other
  verify ((← c.getOption .globalSession key) == some "inherited") "inherited hook invocation"
  c.setHook scope event "set-option -ag @fired b" (.slot 21)
  c.setHook scope event "set-option -g @fired a" .append
  let localHooks ← c.getHooks scope event
  verify (localHooks.map (·.map (·.index)) == some #[0, 21]) "sparse hook indices"
  c.invokeHook session event
  verify ((← c.getOption .globalSession key) == some "ab") "sparse invocation order"
  c.unsetHook scope event (some 0)
  let single ← c.getHooks scope event
  verify (single.map (·.map (·.index)) == some #[21]) "unset removed a different index"
  c.unsetHook scope event (some 21)
  verify ((← c.getHooks scope event) == some #[]) "local empty hook array"
  c.unsetHook scope event
  c.invokeHook session event
  verify ((← c.getOption .globalSession key) == some "inherited") "restored inherited hook"

/-- Scoped options, sparse hooks, exact buffer operations and safe staging. -/
public def runSettings : Suite Unit := do
  scenario settings
  scenario hooks
  scenario buffers
  scenario bufferNames

end Tests
