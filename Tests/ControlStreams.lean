module

public import Tests.Scenario
import Tmux.Control

/-! Exercise each delivery contract against a real pane and an independently observed daemon.
All cases run inside the same isolated fixture on the supported side of the version gate. -/

namespace Tests
open Tmux

/-- Checks the caller's expected bytes across arbitrary boundaries in tmux notifications. -/
private def readBytes (client : Control .bytes) (pane : PaneRef) (expected : ByteArray) :
    TmuxIO Unit := do
  let untilMs := (← IO.monoMsNow) + 4000
  let mut seen := ByteArray.empty
  while seen.size < expected.size do
    let left := Std.Time.Millisecond.Offset.ofNat (untilMs - (← IO.monoMsNow))
    let data ← client.nextOutput { timeout := left }
    unless data.pane == pane.id do throw (.invalid "byte stream changed panes")
    seen := seen ++ data.bytes
  unless seen == expected do throw (.invalid s!"changed pane bytes {repr seen.data}")

/--
The first write is triggered by attachment, before a caller can issue a control command.
An unbuffered raw terminal keeps control bytes independent of the terminal line discipline.
-/
private def traffic (c : Connection) (session : SessionRef) (p : PaneRef) : Scenario Unit := do
  let command := "stty raw -echo && printf READY && " ++
    "dd bs=1 count=1 of=/dev/null 2>/dev/null && printf '\\377\\000\\134\\r\\n' && exec cat"
  let source ← c.splitPane p { command := .shell command }
  let _ ← c.waitForText source "READY"
  let hook := s!"send-keys -t {source.id} -l g"
  let _ ← c.raw #["set-hook", "-g", "client-attached", hook]
  let _ ← c.withControl session { delivery := .bytes } fun client => do
    readBytes client source ⟨#[255, 0, 92, 13, 10]⟩
    let message := "界' \"$x\" \\%end #{pane_id};"
    let _ ← client.sendText source message
    readBytes client source message.toUTF8
  let _ ← c.raw #["set-hook", "-gu", "client-attached"]
  c.killPane source

/-- At least one notification triggers a new observation. The previous value remains immutable. -/
private def coalesced (c : Connection) (session : SessionRef) (p : PaneRef) : Scenario Unit := do
  c.setPaneTitle p "initial"
  let values ← c.withControl session { delivery := .snapshots, maxEvents := 1 } fun client => do
    let before ← c.clientCount
    let original ← client.nextSnapshot
    if (← c.clientCount) != before then
      throw (.invalid "control nextSnapshot launched a subprocess")
    let token ← CancelToken.new
    token.cancel
    let .error (.cancelled _) ← (client.nextSnapshot { cancel := some token }).toBaseIO
      | throw (.invalid "cancelled wait consumed a change")
    c.setPaneTitle p "middle"
    c.setPaneTitle p "last"
    let latest ← client.nextSnapshot
    let old ← original.panes.one
    let new ← latest.panes.one
    return (old.title, new.title)
  verify (values == ("initial", "last")) "changed observation or stale watch"
  c.setPaneTitle p "aaaa"
  let eqTitle ← c.withControl session { delivery := .snapshots } fun client => do
    let first ← client.nextSnapshot
    if (← first.panes.one).title != "aaaa" then
      throw (.invalid "missing equal-length initial title")
    c.setPaneTitle p "bbbb"
    let second ← client.nextSnapshot { timeout := 3000 }
    return (← second.panes.one).title
  verify (eqTitle == "bbbb") "equal-length title change missed subscription"

/-- Retained bytes precede a visible terminal failure. Catching it cannot hide the gap. -/
private def overflow (c : Connection) (session : SessionRef) (p : PaneRef) : Scenario Unit := do
  let report ← c.withControlReport session { delivery := .bytes, eventBytes := 4 } fun client => do
    c.sendText p "overflow"
    let _ ← c.waitForText p "overflow"
    let untilMs := (← IO.monoMsNow) + 3000
    repeat
      let left := Std.Time.Millisecond.Offset.ofNat (untilMs - (← IO.monoMsNow))
      match ← (client.nextOutput { timeout := left }).toBaseIO with
      | .ok _ => continue
      | .error (.overflow _) => return ()
      | .error e => throw e
  verify ((report.body matches .ok ()) && (report.terminal matches some (.overflow _)) &&
    (report.result matches .error (.overflow _))) "overflow was silent"
  verify (report.exitCode.isSome && report.cleanup.isEmpty) "overflow client was not reaped"
  verify ((← c.project Tmux.Format.clients).isEmpty) "overflow leaked an attachment"

/-- Distinguishes a lost subscription from an empty stream. Requires a fresh explicit attachment. -/
private def disconnect (c : Connection) (session : SessionRef) : Scenario Unit := do
  let report ← c.withControlReport session { delivery := .bytes } fun client => do
    c.killSession session
    let .error .closed ← client.nextOutput.toBaseIO
      | throw (.invalid "lost session did not close its byte stream")
    let .error .closed ← client.listSessions.toBaseIO
      | throw (.invalid "disconnected writer accepted another request")
    return client
  verify ((report.terminal matches some .closed) && report.exitCode.isSome &&
    report.cleanup.isEmpty) "disconnect lost terminal state"
  let old ← TmuxIO.ofExcept report.body
  let new ← c.createSession { name := "replacement", command := cat }
  let listing ← c.withControl new.session {} fun client => client.listSessions
  verify (listing.value == #[new.session.id] && new.session.id != session.id)
    "reconnected to stale session"
  verify ((← old.nextOutput.toBaseIO) matches .error .closed) "old stream attached again"

/-- Exercises ordered delivery, coalescing and two independent forms of loss. -/
public def controlStreams (c : Connection) (session : SessionRef) : Scenario Unit := do
  let p ← initialPane c
  traffic c session p
  coalesced c session p
  overflow c session p
  disconnect c session

end Tests
