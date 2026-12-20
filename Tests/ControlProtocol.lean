module

public import Tests.Check
import Tmux.Control.Protocol

/-! Wire examples exercise the line state without starting a tmux process.
These bytes agree with the separate control client tests on the supported releases. -/

namespace Tests
open Tmux Tmux.Control

/-- Feeds exactly one complete line. A partial block must never publish a receipt. -/
private def more (s : Decoder) (line : String) : Suite Decoder := do
  let (next, item) ← must (s.step line.toUTF8 1024)
  check item.isNone "premature control response"
  return next

/-- Matches time, command number and origin independently and preserves body bytes. -/
private def guards : Suite Unit := do
  let s : Decoder := {}
  let pending ← more s "%begin 1700000000 7 1"
  let rows ← more pending "%0" >>= (more · "%output %1 literal")
  let (done, some (.block result)) ← must (rows.step "%end 1700000000 7 1".toUTF8 1024)
    | throw (IO.userError "missing guarded response")
  check (result.guard == ⟨1700000000, 7, true⟩ && result.ok &&
    result.body == "%0\n%output %1 literal\n".toUTF8) "percent rows inside reply"
  for stop in ["%end 1700000001 7 1", "%error 1700000000 8 1", "%end 1700000000 7 0",
      "%begin 1700000000 7 1", "%end", "%end invalid"] do
    check (rows.step stop.toUTF8 1024 matches .error (.protocol _)) s!"bad stop {stop}"
  for start in ["%end 12 9 1", "%begin 12 7 1", "%begin 12 5 0", "%begin 12 08 1",
      "%begin 12 8 2", "%begin 12 8 1 more", "%error 4 1 0", "unexpected text"] do
    check (done.step start.toUTF8 1024 matches .error (.protocol _)) s!"bad start {start}"
  let hook ← more done "%begin 1700000000 22 0" >>= (more · "owner text")
  let (after, some (.block generated)) ← must (hook.step "%end 1700000000 22 0".toUTF8 1024)
    | throw (IO.userError "missing generated block")
  check (!generated.guard.fromClient && generated.body == "owner text\n".toUTF8) "hook output"
  let fail ← more after "%begin 1700000001 23 1" >>= (more · "command failed")
  let (_, some (.block response)) ← must (fail.step "%error 1700000001 23 1".toUTF8 1024)
    | throw (IO.userError "missing error guard")
  check (!response.ok && response.guard.fromClient) "error lost origin"
  check ((done.finish .empty).isOk && !(rows.finish .empty).isOk &&
    !(done.finish "%ex".toUTF8).isOk) "truncated input"
  check (rows.step "x".toUTF8 10 matches .error (.overflow _)) "excess aggregate output"
  check (s.step "%output %1 abc".toUTF8 5 matches .error (.overflow _)) "excess input line"

/-- Includes a NUL, invalid UTF-8, a literal backslash and conventional line endings. -/
private def outputBytes : Suite Unit := do
  let line := "%output %42 \\000\\377\\134\\015\\012 %end".toUTF8
  let .output item ← must (notification line) | throw (IO.userError "missing output")
  check (item.pane == ⟨42⟩ &&
    item.bytes == ByteArray.mk #[0, 255, 92, 13, 10] ++ " %end".toUTF8) "binary pane output"
  let raw := "%unknown future-protocol ".toUTF8.push 255
  let .notification (.unknown kept) ← must (notification raw)
    | throw (IO.userError "lost unknown event")
  check (raw == kept) "preserve unknown event bytes"
  let .notification (.sessionChanged sid sname) ←
      must (notification "%session-changed $3 my work".toUTF8)
    | throw (IO.userError "lost session-changed")
  check (sid == ⟨3⟩ && sname == "my work") "parsed session-changed"
  let .notification .sessionsChanged ← must (notification "%sessions-changed".toUTF8)
    | throw (IO.userError "lost sessions-changed")
  let .notification (.sessionRenamed rn) ← must (notification "%session-renamed new name".toUTF8)
    | throw (IO.userError "lost session-renamed")
  check (rn == "new name") "parsed session-renamed"
  let .notification (.windowAdd wa) ← must (notification "%window-add @7".toUTF8)
    | throw (IO.userError "lost window-add")
  check (wa == ⟨7⟩) "parsed window-add"
  let .notification (.windowClose wc) ← must (notification "%window-close @7".toUTF8)
    | throw (IO.userError "lost window-close")
  check (wc == ⟨7⟩) "parsed window-close"
  let .notification (.unlinkedWindowAdd uwa) ←
      must (notification "%unlinked-window-add @8".toUTF8)
    | throw (IO.userError "lost unlinked-window-add")
  check (uwa == ⟨8⟩) "parsed unlinked-window-add"
  let .notification (.unlinkedWindowClose uwc) ←
      must (notification "%unlinked-window-close @8".toUTF8)
    | throw (IO.userError "lost unlinked-window-close")
  check (uwc == ⟨8⟩) "parsed unlinked-window-close"
  let .notification (.windowRenamed wrId wrName) ←
      must (notification "%window-renamed @7 editor".toUTF8)
    | throw (IO.userError "lost window-renamed")
  check (wrId == ⟨7⟩ && wrName == "editor") "parsed window-renamed"
  let .notification (.windowPaneChanged wpW wpP) ←
      must (notification "%window-pane-changed @7 %12".toUTF8)
    | throw (IO.userError "lost window-pane-changed")
  check (wpW == ⟨7⟩ && wpP == ⟨12⟩) "parsed window-pane-changed"
  let .notification (.layoutChange lcW lcL lcV lcF) ←
      must (notification "%layout-change @7 abcd abcd *".toUTF8)
    | throw (IO.userError "lost layout-change")
  check (lcW == ⟨7⟩ && lcL == "abcd" && lcV == "abcd" && lcF == "*") "parsed layout-change"
  for bad in ["%session-changed $3", "%window-renamed @7",
      "%layout-change @7 abcd", "%subscription-changed sub"] do
    check (!(notification bad.toUTF8).isOk) s!"rejected truncated notification: {bad}"
  let .notification (.clientSessionChanged ccName ccSid ccSname) ←
      must (notification "%client-session-changed /dev/pts/1 $2 dev box".toUTF8)
    | throw (IO.userError "lost client-session-changed")
  check (ccName == "/dev/pts/1" && ccSid == ⟨2⟩ && ccSname == "dev box")
    "parsed client-session-changed"
  let .notification (.subscriptionChanged subName subVal) ←
      must (notification "%subscription-changed my_sub val".toUTF8)
    | throw (IO.userError "lost subscription-changed")
  check (subName == "my_sub" && subVal == "val".toUTF8) "parsed subscription-changed"
  for bad in ["%output @0 data", "%output %0", "%output %0 \\", "%output %0 \\12",
      "%output %0 \\400", "%output %0 \\078", "%pause %01", "%continue @1",
      "%extended-output %0 5 : bytes", "%session-changed @1 bad", "%window-add %1",
      "%window-pane-changed @1 @2"] do
    check (!(notification bad.toUTF8).isOk) s!"malformed notification {bad}"
  for i in [:256] do
    let b := i.toUInt8
    let octets := ByteArray.mk (escapeByte b).toArray
    check ((decodeOutput octets).toOption == some (ByteArray.mk #[b])) "octal byte inverse"

/-- Checks that untrusted data cannot introduce another control command or line. -/
private def controlWords : Suite Unit := do
  let wire ← must (encodeLine #["x", "a;\n", "", "\\"])
  check (wire == "\"\\170\" \"\\141\\073\\012\" \"\" \"\\134\"\n".toUTF8) "quoted control words"
  let long := String.ofList (List.replicate 16384 'a')
  for args in [#[], #["x", "\x00"], #[long]] do
    check (encodeLine args matches .error (.invalid _)) "invalid control request"

/-- Runs the pure control guard, binary output and input quoting cases. -/
public def controlProtocol : Suite Unit := guards *> outputBytes *> controlWords

end Tests
