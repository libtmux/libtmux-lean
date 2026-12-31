module

public import Tests.Scenario
import all Tmux.Scope
import all Tmux.OwnedProgram

/-! Owned programs: literal arguments, exit evidence, bounded output and cleanup. -/

open Tmux
namespace Tests

/-- Decode tmux's exit fields on both platform spellings and keep one-word programs and
trailing separators literal. A wrong table here would report the wrong signal on macOS. -/
public def programCodec : Suite Unit := do
  let term : OwnedProgram.Signal := ⟨some 15, some "TERM"⟩
  for report in ["15", "term", "TERM", "SIGTERM", "sigterm"] do
    check (OwnedProgram.Signal.ofReport report == term) s!"signal report {report}"
  check (OwnedProgram.Signal.ofReport "10" == ⟨some 10, none⟩) "platform-specific number"
  check (OwnedProgram.Signal.ofReport "usr1" == ⟨none, some "USR1"⟩) "platform-specific name"
  check ((OwnedProgram.Exit.ofFields "7" "").toOption == some (some (.exited 7))) "exit status"
  check ((OwnedProgram.Exit.ofFields "" "9").toOption ==
    some (some (.signaled ⟨some 9, some "KILL"⟩))) "signal without a status"
  check ((OwnedProgram.Exit.ofFields "" "").toOption == some none) "no exit recorded"
  for bad in ["256", "-1", "07", "x"] do
    check (OwnedProgram.Exit.ofFields bad "" matches .error (.decode _)) s!"status {bad}"
  check ((OwnedProgram.Exit.exited 7).status? == some 7 &&
    (OwnedProgram.Exit.exited 7).signal? == none &&
    (OwnedProgram.Exit.signaled term).status? == none &&
    (OwnedProgram.Exit.signaled term).signal? == some term) "exit accessors"
  let reading : OwnedProgram.Reading := ⟨true, "7", "", "", 0⟩
  check (reading.exit.toOption == some (some (.exited 7))) "dead pane with a status"
  check ({ reading with dead := false }.exit.toOption == some none) "terminal still open"
  check ({ reading with status := "" }.exit.toOption == some none) "dead before collection"
  -- tmux gives a single word to a shell, so it must never be sent alone.
  let one ← must ((← must (OwnedProgram.direct #["true"])).words)
  check (one == #["/bin/sh", "-c", "exec \"$@\"", "sh", "true"]) "one-word program"
  let many ← must ((← must (OwnedProgram.direct #["printf", "%s", "a b", "", "x;"])).words)
  check (many == #["printf", "%s", "a b", "", "x;"]) "words pass unchanged"
  for bad in [#[], #[""], #["-v"], #["a", "b\x00c"]] do
    check (OwnedProgram.direct bad matches .error (.invalid _)) s!"refused argv {bad}"
  check (OwnedProgram.direct #["-v", "x"]).isOk "leading dash with arguments"
  let respawn ← must (Command.respawnWords "respawn-pane" "%1" {
    command := ← must (OwnedProgram.direct #["printf", "x;", ";"]) })
  check ((← must (Internal.groupArgs #[respawn])) ==
    #["respawn-pane", "-t", "%1", "-k", "--", "printf", "x\\;", "\\;"]) "separators escaped"
  let rows := "one\ntwo\n\n\n".toUTF8
  let all := OwnedProgram.bound rows {} false
  check (all.bytes == "one\ntwo\n".toUTF8 && !all.truncated) "blank rows dropped"
  let tail := OwnedProgram.bound rows { bytes := 6 } false
  check (tail.bytes == "two\n".toUTF8 && tail.truncated) "cut at a row"
  let wide := OwnedProgram.bound "aé\n".toUTF8 { bytes := 2 } false
  check (wide.bytes == "\n".toUTF8 && wide.truncated) "cut outside a UTF-8 sequence"
  check ((OwnedProgram.bound .empty {} true).truncated &&
    (OwnedProgram.bound "\n\n".toUTF8 {} false).bytes.isEmpty) "empty screen"
  check ((OwnedProgram.bound rows { bytes := 0 } false).bytes.isEmpty) "zero byte limit"
  -- tmux before 3.7 drops unread output of a pane without a pipe when the program ends.
  check ((OwnedProgram.drain Version.minimum ⟨1⟩).toOption ==
    some #[#["pipe-pane", "-t", "%1", "--", "exec cat >/dev/null"]] &&
    (OwnedProgram.drain (.stable 6) ⟨1⟩).toOption.map (·.size) == some 1) "pipe before 3.7"
  check ((OwnedProgram.drain (.stable 7) ⟨1⟩).toOption == some #[]) "no pipe from 3.7"
  for cap in [Capability.programArgv, .programOwned] do
    check (Version.minimum.supports cap && cap.since == Version.minimum) s!"{cap.id} at floor"
    check ((Version.stable 3).require cap matches .error (.unsupportedVersion "3.3"))
      s!"{cap.id} below the floor"

/-- Run one program to its end and decode its screen. Only for programs whose output is
not compared: tmux can drop what a program writes just before it ends. -/
private def ran (c : Connection) (s : SessionRef) (argv : Array String)
    (opts : OwnedProgram.Options := {}) : TmuxIO (OwnedProgram.Exit × String) := do
  let result ← c.runProgram s argv opts
  return (result.exit, ← TmuxIO.ofExcept result.output.text)

/-- Run a program that prints and then reads a line. Release it only after {lit}`mark`,
the last thing it prints, is on the screen, so the output compared here never depends on
what tmux read before it closed the terminal. A program that ends early or never prints
the mark is returned as it is, for the caller's assertion to describe. -/
private def shown (c : Connection) (s : SessionRef) (argv : Array String) (mark : String)
    (opts : OwnedProgram.Options := {}) (limits : OwnedProgram.Limits := {}) :
    TmuxIO OwnedProgram.Result :=
  c.withProgram s argv (opts := opts) fun p => do
    for _ in [0:150] do
      let seen ← TmuxIO.ofExcept (← p.collect).text
      if (seen.splitOn mark).length > 1 || (← p.poll).isSome then break
      IO.sleep 20
    if (← p.poll).isNone then c.sendKeys p.pane #[.enter]
    return ⟨← p.wait, ← p.collect limits⟩

/-- The same run with its screen decoded. -/
private def said (c : Connection) (s : SessionRef) (argv : Array String) (mark : String)
    (opts : OwnedProgram.Options := {}) : TmuxIO (OwnedProgram.Exit × String) := do
  let result ← shown c s argv mark opts
  return (result.exit, ← TmuxIO.ofExcept result.output.text)

/-- Print every argument with a bar after it, then wait for a line. -/
private def bars : String := "printf '%s|' \"$@\"; echo; read reply"

/-- A status, a signal and a program that ended before the first reading are each reported.
Without retention armed before the start, the last one loses its pane and its status. -/
private def exits (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let (seven, _) ← ran c s #["/bin/sh", "-c", "exit 7"]
  verify (seven == .exited 7) s!"exit 7, got {repr seven}"
  let sleeper ← c.startProgram s #["sleep", "600"]
  verify ((← sleeper.poll).isNone) "running program has no exit"
  let slow ← (sleeper.wait { timeout := 150 }).toBaseIO
  verify (slow matches .error (.deadline _)) "wait reports its deadline"
  let piped := (String.fromUTF8! (← c.raw #["display-message", "-p", "-t",
    sleeper.pane.id.render, "#{pane_pipe}"]).stdout).trimAscii.toString
  let expected := if c.daemon.version.atLeast (.stable 7) then "0" else "1"
  verify (piped == expected) s!"pipe on the pane only before 3.7, got {piped}"
  sleeper.terminate
  let ended ← sleeper.wait
  verify (ended == .signaled ⟨some 15, some "TERM"⟩) s!"SIGTERM, got {repr ended}"
  verify (ended.status?.isNone) "signalled program has no status"
  sleeper.terminate
  sleeper.close
  let quick ← c.startProgram s #["/bin/sh", "-c", "exit 3"]
  IO.sleep 1000
  let first ← quick.poll
  verify (first == some (.exited 3)) s!"exit before the first reading, got {repr first}"
  quick.close
  let stubborn ← c.startProgram s #["/bin/sh", "-c", "trap '' TERM; echo ready; exec sleep 600"]
  let _ ← c.waitForText stubborn.pane "ready"
  let shown ← TmuxIO.ofExcept (← stubborn.collect).text
  verify (shown == "ready\n") s!"output of a running program, got {repr shown}"
  stubborn.terminate (force := true)
  let killed ← stubborn.wait
  verify (killed == .signaled ⟨some 9, some "KILL"⟩) s!"SIGKILL, got {repr killed}"
  stubborn.close

/-- Each word reaches the program as written. A shell or tmux's own parser in the path
would split the space, expand the dollar or the format, drop the empty word, or end the
command at the semicolon. A one-word program sent bare would be a shell command line. -/
private def arguments (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let (exit, text) ← said c s #["/bin/sh", "-c", bars, "sh", "a b", "$HOME", "", "x;"] "x;|"
  verify (exit == .exited 0 && text == "a b|$HOME||x;|\n") s!"literal words, got {repr text}"
  let (_, odd) ← said c s
    #["/bin/sh", "-c", bars, "sh", ";", "it's", "a\\b", "#{pane_id}", "~", "-x"] "-x|"
  verify (odd == ";|it's|a\\b|#{pane_id}|~|-x|\n") s!"other syntax, got {repr odd}"
  let (instant, nothing) ← ran c s #["true"]
  verify (instant == .exited 0 && nothing.isEmpty) "one-word program that exits at once"
  let (absent, _) ← ran c s #["false"]
  verify (absent == .exited 1) s!"one-word program's own status, got {repr absent}"
  -- A shell reading this one word as a command line would split, expand and end it.
  let alone ← IO.FS.withTempDir fun dir => do
    let file := dir / "two words $HOME;"
    IO.FS.writeFile file "#!/bin/sh\necho \"ran $# in $(pwd)\"\nread reply\n"
    IO.setAccessRights file { user := { read := true, write := true, execution := true } }
    said c s #[file.toString] "ran 0 in /" { directory := some "/" }
  verify (alone == (.exited 0, "ran 0 in /\n"))
    s!"one-word path with shell syntax, got {repr alone}"
  let (_, value) ← said c s
    #["/bin/sh", "-c", "printf '%s\\n' \"$LT_OWNED\"; read reply"] "a b;" {
    env := #[("LT_OWNED", "a b;")], name := some "owned" }
  verify (value == "a b;\n") s!"environment, got {repr value}"
  let (missing, _) ← ran c s #["libtmux-no-such-program", "x"]
  verify (missing == .exited 1) s!"program tmux could not execute, got {repr missing}"
  let before := (← c.snapshot).panes.size
  for bad in [#[], #[""], #["-v"]] do
    let refused ← (c.startProgram s bad).toBaseIO
    verify (refused matches .error (.invalid _)) s!"refused argv {bad}"
  verify ((← c.snapshot).panes.size == before) "a refused argv created a pane"

/-- Closing removes the created pane and its window and leaves the session that was
there before. A leak here would grow the caller's session by one window per run. -/
private def cleanup (c : Connection) : Scenario Unit := do
  let before ← c.snapshot
  let s ← c.oneSessionRef before.sessions
  let kept ← c.onePaneRef before.panes
  let p ← c.startProgram s #["sleep", "600"]
  let during ← c.snapshot
  verify (during.panes.size == 2 && during.windows.size == 2) "one new pane in one new window"
  verify (during.panes.any (·.id == p.pane.id)) "handle names the new pane"
  p.close
  let after ← c.snapshot
  verify (after.panes.size == 1 && after.panes.all (·.id == kept.id)) "created pane removed"
  verify (after.windows.size == 1) "created window removed"
  verify (after.sessions.size == 1 && after.sessions.all (·.id == s.id)) "session survives"
  p.close
  verify ((← p.poll.toBaseIO) matches .error (.stale _)) "closed handle is stale"
  let failed ← (c.withProgram s #["sleep", "600"] fun running => do
    let _ ← running.poll
    throw (Error.invalid "body") : TmuxIO Unit).toBaseIO
  verify (failed matches .error (.invalid "body")) "body failure survives cleanup"
  verify ((← c.snapshot).panes.size == 1) "failed body left a pane"
  let late ← (c.runProgram s #["sleep", "600"] {} {} { timeout := 1000 }).toBaseIO
  verify (late matches .error (.deadline _)) "run reports its deadline"
  verify ((← c.snapshot).panes.size == 1) "timed out run left a pane"
  let gone ← c.withProgram s #["sleep", "600"] fun running => do
    c.killPane running.pane
    return (← running.poll.toBaseIO)
  verify (gone matches .error (.stale _)) "pane removed by someone else"
  verify ((← c.snapshot).sessions.size == 1) "session survives a foreign removal"

/-- History rows and bytes are both capped, and the caller is told when either cut
something. An unbounded read could return megabytes from a noisy program. -/
private def bounded (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let count := "i=0; while [ $i -lt 300 ]; do echo line$i; i=$((i+1)); done; read reply"
  let all ← shown c s #["/bin/sh", "-c", count] "line299"
  let rows := (← TmuxIO.ofExcept all.output.text).splitOn "\n"
  verify (rows.length == 301 && rows.head? == some "line0" && !all.output.truncated)
    s!"all rows within the defaults, got {rows.length}"
  let few ← shown c s #["/bin/sh", "-c", count] "line299" {} { lines := 5 }
  let kept := (← TmuxIO.ofExcept few.output.text).splitOn "\n"
  verify (few.output.truncated && kept.length < 60 && kept.contains "line299")
    s!"history rows capped, got {kept.length}"
  let small ← shown c s #["/bin/sh", "-c", count] "line299" {} { bytes := 20 }
  let tail ← TmuxIO.ofExcept small.output.text
  verify (small.output.truncated && tail == "line298\nline299\n") s!"bytes capped, got {repr tail}"

/-- A daemon below the floor is refused before any command, so no pane appears. The
record claims tmux 3.3 while the real server would accept every command, so only the
version check stands between the call and a new pane. -/
private def floor (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let old : Connection := { c with daemon := { c.daemon with version := .stable 3 } }
  let panes := (← c.snapshot).panes.size
  let clients ← c.clientCount
  let refused := fun (result : Except Error Unit) (label : String) =>
    let got := match result with
      | .ok () => "a started program"
      | .error e => toString e
    verify (result matches .error (.unsupportedVersion "3.3")) s!"{label} on 3.3 got {got}"
  refused (← (discard <| old.startProgram s #["true"]).toBaseIO) "startProgram"
  refused (← (discard <| old.runProgram s #["true"]).toBaseIO) "runProgram"
  refused (← (old.withProgram s #["true"] fun _ => pure ()).toBaseIO) "withProgram"
  verify ((← c.clientCount) == clients) "a refused start launched a client"
  verify ((← c.snapshot).panes.size == panes) "a refused start created a pane"
  verify (c.supports .programArgv && c.supports .programOwned) "supported on this daemon"

/-- Live owned-program tests on the daemon selected by the runner. -/
public def programs : Suite Unit := do
  scenario exits
  scenario arguments
  scenario cleanup
  scenario bounded
  scenario floor

end Tests
