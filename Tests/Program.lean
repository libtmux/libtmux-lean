module

public import Tests.Scenario
import all Tmux.Scope
import all Tmux.OwnedProgram

/-! Owned programs: literal arguments, exit evidence, bounded output, cleanup and the
refusal on a daemon older than tmux 3.7. -/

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
  let reading : OwnedProgram.Reading := ⟨true, true, "7", "", 0, false⟩
  check (reading.exit.toOption == some (some (.exited 7))) "dead pane with a status"
  check ({ reading with dead := false }.exit.toOption == some (some (.exited 7)))
    "a status while the terminal is still open"
  check ({ reading with status := "" }.exit.toOption == some none) "dead before collection"
  for (shown, start) in [("42 9001\n", "9001"),
      ("42 Thu Dec 3 15:57:02 2026\n", "Thu Dec 3 15:57:02 2026")] do
    check (OwnedProgram.startOfOrigin 42 shown.toUTF8 == some start) s!"a start time in {shown}"
  -- No process, one without a start time, another parent, and text a script must not get.
  for bad in [" \n", "", "42\n", "42 \n", "43 9001\n", "42 9001; id\n", "42 $(id)\n"] do
    check (OwnedProgram.startOfOrigin 42 bad.toUTF8 == none) s!"no child in {repr bad}"
  let named : List (OwnedProgram.Exit × String) := [(.exited 7, "exit status 7"),
    (.signaled term, "signal 15 (TERM)"), (.signaled ⟨some 10, none⟩, "signal 10"),
    (.signaled ⟨none, some "USR1"⟩, "signal USR1")]
  for (exit, text) in named do check (toString exit == text) s!"{text}, got {exit}"
  -- tmux gives a single word to a shell, so it must never be sent alone.
  let one ← must ((← must (OwnedProgram.direct #["true"])).words)
  check (one == #["/usr/bin/env", "true"]) "one-word program"
  let many ← must ((← must (OwnedProgram.direct #["printf", "%s", "a b", "", "x;"])).words)
  check (many == #["printf", "%s", "a b", "", "x;"]) "words pass unchanged"
  for bad in [#[], #[""], #["-v"], #["a", "b\x00c"]] do
    check (OwnedProgram.direct bad matches .error (.invalid _)) s!"refused argv {bad}"
  check (OwnedProgram.direct #["-v", "x"]).isOk "leading dash with arguments"
  let found ← must ((← must (OwnedProgram.direct #["tool", "a b"] (some "/opt/x y"))).words)
  check (found == #["/usr/bin/env", "PATH=/opt/x y", "tool", "a b"]) "a program with its own PATH"
  -- `env` would set a variable and print its whole environment instead of starting this one.
  let odd ← must ((← must (OwnedProgram.direct #["a=b"])).words)
  check (odd == #["/usr/bin/env", "nice", "-n", "0", "a=b"]) "a program name with '='"
  check (OwnedProgram.direct #["-v", "x"] (some "/bin") matches .error (.invalid _))
    "leading dash with a PATH"
  let respawn ← must (Command.respawnWords "respawn-pane" "%1" {
    command := ← must (OwnedProgram.direct #["printf", "x;", ";"]) })
  check ((← must (Internal.groupArgs #[respawn])) ==
    #["respawn-pane", "-t", "%1", "-k", "--", "printf", "x\\;", "\\;"]) "separators escaped"
  -- A hook's lines can stand before and after the row, and can end without the row.
  let seen := (OwnedProgram.afterMark "row-1-" "hello\nrow-1-2:%1,\nhello\n".toUTF8)
  check (seen == some "2:%1,\n".toUTF8) "row between a hook's lines"
  check (OwnedProgram.afterMark "row-1-" "hello\nrow-2-\n".toUTF8 == none) "reply without the row"
  check (OwnedProgram.marked "m-" "m-%1\nm-%2\nhello m-%3\nm-%4".toUTF8 ==
    #["%1\n", "%2\n", "%3\n"].map (·.toUTF8)) "every whole line with the mark"
  -- tmux leaves the digit out when it gives up on a FORMAT. That is no sign of a respawn.
  check (OwnedProgram.Reading.ofRow ⟨1⟩ "row-1-" "row-1-2:%1,\n".toUTF8 1024 matches
    .error (.protocol _)) "row without its first digit"
  check (OwnedProgram.recordedPid "142 sleep 600\n".toUTF8 == some 42) "process ID of a start"
  for bad in ["042 sleep 600\n", "1 sleep 600\n", "11 sleep 600\n", "1\n", "\n", "1-1 x\n"] do
    check (OwnedProgram.recordedPid bad.toUTF8 == none) s!"start without a process ID: {repr bad}"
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
  -- Both entries start at 3.7. The newest older release is refused by name.
  let older : Version := ⟨3, 6, .stable (some 'b')⟩
  for cap in [Capability.programArgv, .programOwned] do
    check (cap.since == .stable 7 && (Version.stable 7).supports cap) s!"{cap.id} from 3.7"
    let named := match older.require cap with
      | .error (.unsupported feature version) => feature == .capability cap && version == older
      | _ => false
    check (named && !older.supports cap) s!"{cap.id} refused on 3.6b"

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

/-- Describe a result by its error or by {lit}`no error`. -/
private def told (result : Except Error α) : String :=
  match result with
  | .ok _ => "no error"
  | .error (.cleanup body issues) => s!"Error.cleanup (body {body.map toString}) {issues}"
  | .error e => toString e

/-- Require {lit}`Error.stale` from every call that would speak for the program, on a pane
that holds another one. The handle remembers the first such answer, so each call gets a handle
that has seen nothing, unless {lit}`seen` says that {lit}`p` has. -/
private def disowned (p : OwnedProgram) (label : String) (seen := false) : Scenario Unit := do
  let shown := fun (output : OwnedProgram.Output) => s!"{repr (String.fromUTF8? output.bytes)}"
  let calls : List (String × (OwnedProgram → TmuxIO String)) := [
    ("poll", fun p => return s!"{repr (← p.poll)}"),
    ("wait", fun p => return s!"{repr (← p.wait { timeout := 3000 })}"),
    ("collect", fun p => return shown (← p.collect)),
    ("terminate", fun p => do p.terminate; return "no error"),
    ("terminate with force", fun p => do p.terminate (force := true); return "no error")]
  for (call, use) in calls do
    let fresh := { p with released := ← IO.mkRef false }
    let result ← (use (if seen then p else fresh)).toBaseIO
    let got := match result with
      | .ok value => value
      | .error e => toString e
    verify (result matches .error (.stale _)) s!"{label}: {call} got {got}"

/-- The IDs of all panes, as tmux lists them. -/
private def paneIds (c : Connection) : TmuxIO (List String) := do
  let out ← c.raw #["list-panes", "-a", "-F", "#{pane_id}"]
  return ((String.fromUTF8! out.stdout).splitOn "\n").filter (!·.isEmpty)

/-- A pane somebody respawned is theirs. {lit}`release` must succeed there and leave the pane
as it is, with whatever runs or ended in it. The test then removes the pane itself. -/
private def leftAlone (c : Connection) (pane : PaneRef) (label : String)
    (release : Scenario Unit) : Scenario Unit := do
  let state := do
    let out ← c.raw #["list-panes", "-a", "-f", "#{==:#{pane_id}," ++ pane.id.render ++ "}",
      "-F", "#{pane_pid} #{pane_dead} #{pane_dead_status} #{pane_start_command}"]
    return (String.fromUTF8! out.stdout).trimAscii.toString
  let before ← state
  verify (!before.isEmpty) s!"{label}: the respawned pane exists"
  release
  -- A removed pane's program ends with it, and tmux lists neither from then on.
  IO.sleep 100
  let after ← state
  verify (after == before) s!"{label}: the pane read {repr before} and now {repr after}"
  c.killPane pane

/-- A program can close its terminal, ignore the hang-up signal and go on. tmux 3.8 then
prints no process ID for the pane, which is no sign of a respawn. The signal must reach the
program there too, and never a process the handle cannot identify. -/
private def detached (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let script := "trap '' HUP; echo ready; exec </dev/null >/dev/null 2>&1; exec sleep 600"
  let cases : List (Bool × OwnedProgram.Signal) :=
    [(false, ⟨some 15, some "TERM"⟩), (true, ⟨some 9, some "KILL"⟩)]
  for (force, signal) in cases do
    let p ← c.startProgram s #["/bin/sh", "-c", script]
    let row := "#{pane_dead}|#{pane_dead_status}|#{pane_dead_signal}|#{pane_pid}"
    -- On macOS tmux does not see the terminal close and goes on naming the process.
    let unnamed := c.daemon.version.atLeast (.stable 8) && !System.Platform.isOSX
    let wanted := s!"0|||{if unnamed then "" else toString p.birth}"
    let mut state := ""
    IO.sleep 300
    for _ in [0:250] do
      let out ← c.raw #["display-message", "-p", "-t", p.pane.id.render, row]
      state := (String.fromUTF8! out.stdout).trimAscii.toString
      if state == wanted then break
      IO.sleep 20
    verify (state == wanted) s!"a program without its terminal reads {state}"
    verify ((← p.poll).isNone) "a program without its terminal still runs"
    -- The first program shows the plain case, the second one what is refused before it.
    for started in if force then [none, some "another start"] else [] do
      let other := { p with started }
      let result ← (other.terminate (force := true)).toBaseIO
      let got := match result with
        | .ok () => "a signal sent"
        | .error e => toString e
      verify (result matches .error (.protocol _)) s!"a process started {started} got {got}"
      let left ← (p.wait { timeout := 200 }).toBaseIO
      verify (left matches .error (.deadline _)) "the unidentified process still runs"
    let result ← (p.terminate (force := force)).toBaseIO
    let got := match result with
      | .ok () => "a signal sent"
      | .error e => toString e
    verify result.isOk s!"terminate (force := {force}) without a terminal got {got}"
    let ended ← p.wait
    verify (ended == .signaled signal) s!"the signal that ended it, got {repr ended}"
    p.close

/-- The commands {lit}`terminate` lets the daemon run, run by this process on one ID. -/
private def originHere (pid : UInt32) : TmuxIO String := do
  let script := s!"p={pid}; {OwnedProgram.originScript}echo \"$o\""
  let out ← IO.Process.output { cmd := "/bin/sh", args := #["-c", script] }
  return out.stdout.trimAscii.toString

/-- A process ID and a start time can belong to a process the daemon did not start, as when
the ID was recorded in another PID namespace. Only a child of the daemon may get the signal. A
program that chose a misleading name is still one. -/
private def identified (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let other ← IO.Process.spawn { cmd := "sleep", args := #["600"] }
  let p ← c.startProgram s #["sleep", "600"]
  let parent :: date := (← originHere other.pid).splitOn " " | verify false "the process is shown"
  verify (parent == toString (← IO.Process.getPID) && !date.isEmpty) "a child of this process"
  let forged := { p with birth := other.pid.toNat, started := some (" ".intercalate date) }
  let result ← (forged.terminate (force := true)).toBaseIO
  let alive := (← other.tryWait).isNone
  if alive then other.kill
  let _ ← other.wait
  verify (alive && result matches .error (.protocol _))
    s!"a process of another parent: alive {alive}, {told result}"
  verify ((← p.poll).isNone) "the program got no signal either"
  p.close
  let ended ← IO.FS.withTempDir fun dir => do
    -- Linux shows a script under its own name, which here holds another parent's ID.
    let file := dir / "a) S 1 (b"
    IO.FS.writeFile file "#!/bin/sh\necho ready\nread reply\n"
    IO.setAccessRights file { user := { read := true, write := true, execution := true } }
    c.withProgram s #[file.toString] fun p => do
      let _ ← c.waitForText p.pane "ready"
      p.terminate
      p.wait
  verify (ended == .signaled ⟨some 15, some "TERM"⟩) s!"a misleading name, got {repr ended}"

/-- A daemon can be process 1 of a PID namespace of its own, as in a container. Its process IDs
then name strangers here, and {lit}`terminate` must still reach the program. Systems that do not
let a user create a namespace show the same rule in {name}`identified` alone. -/
private def namespaced (c : Connection) : Scenario Unit := do
  let flags := #["-Urpf", "--mount-proc"]
  let allowed ← (IO.Process.output { cmd := "unshare", args := flags.push "true" }).toBaseIO
  unless allowed.toOption.any (·.exitCode == 0) do
    return ← verify ((← originHere (← IO.Process.getPID)) != "") "this process is shown"
  let (got, label) ← IO.FS.withTempDir fun dir => do
    let socket := (dir / "s").toString
    let daemon ← IO.Process.spawn {
      cmd := "unshare", args := flags ++ #[c.executable, "-D", "-S", socket, "-f", "/dev/null"]
      stdin := .null, stdout := .null, stderr := .null }
    for _ in [0:300] do
      if ← (dir / "s").pathExists then break
      IO.sleep 10
    let make := #["-S", socket, "new-session", "-d", "-x", "80", "-y", "24", "/bin/cat"]
    let _ ← IO.Process.output { cmd := c.executable, args := make }
    let result ← (withConnection { endpoint := ⟨dir / "s"⟩, executable := c.executable }
      fun guest => do
        let s ← guest.oneSessionRef (← guest.snapshot).sessions
        guest.withProgram s #["sleep", "600"] fun p => do
          p.terminate
          return (repr (← p.wait { timeout := 3000 }), guest.daemon.pid)).toBaseIO
    let _ ← IO.Process.output { cmd := c.executable, args := #["-S", socket, "kill-server"] }
    let _ ← daemon.wait
    return match result with
      | .ok (ended, pid) => (some (toString ended), s!"daemon {pid}")
      | .error e => (none, toString e)
  let wanted := toString (repr (OwnedProgram.Exit.signaled ⟨some 15, some "TERM"⟩))
  verify (got == some wanted) s!"a program in another PID namespace, got {got}, {label}"

/-- Wait until the pane's program has ended with the wanted status. -/
private def endedWith (c : Connection) (p : OwnedProgram) (status label : String) :
    Scenario Unit := do
  let mut state := ""
  for _ in [0:250] do
    let out ← c.raw #["display-message", "-p", "-t", p.pane.id.render,
      "#{pane_dead} #{pane_dead_status}"]
    state := (String.fromUTF8! out.stdout).trimAscii.toString
    if state == s!"1 {status}" then break
    IO.sleep 20
  verify (state == s!"1 {status}") s!"{label} ended with {state}"

/-- A replacement that has ended must not lend the handle its exit or its output. Before
tmux 3.8 the pane still names the replacement's process then. From 3.8 it names none, so only
another command shows it. The documentation names that limit. -/
private def replacementEnded (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let other := #["/bin/sh", "-c", "echo theirs; exit 42"]
  let same := if c.daemon.version.atLeast (.stable 8) then [] else
    [("the same command", "respawn-pane", #[]), ("respawn-window", "respawn-window", #[])]
  for (label, verb, words) in ("another command", "respawn-pane", other) :: same do
    let p ← c.startProgram s #["/bin/sh", "-c", "echo mine; sleep 1; exit 5"]
    let _ ← c.raw (#[verb, "-k", "-t", p.pane.id.render] ++ words)
    endedWith c p (if words.isEmpty then "5" else "42") label
    disowned p label
    leftAlone c p.pane label p.close
    verify ((← p.poll.toBaseIO) matches .error (.stale _)) s!"{label}: closed handle is stale"

/-- From tmux 3.8 a replacement with the same command cannot be told from the program once it has
ended. A handle that has seen it while it ran must not take its exit for the program's then. -/
private def remembered (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let script := "echo mine; [ -e \"$1\" ] && { read go; exit 42; }; exec sleep 600"
  let uses : List (String × (OwnedProgram → TmuxIO Unit)) := [
    ("poll", fun p => discard p.poll), ("collect", fun p => discard p.collect),
    ("terminate", fun p => p.terminate)]
  for (label, use) in uses do IO.FS.withTempDir fun dir => do
    let second := dir / "second"
    let p ← c.startProgram s #["/bin/sh", "-c", script, "sh", second.toString]
    let _ ← c.waitForText p.pane "mine"
    IO.FS.writeFile second ""
    let _ ← c.raw #["respawn-pane", "-k", "-t", p.pane.id.render]
    let seen ← (use p).toBaseIO
    verify (seen matches .error (.stale _)) s!"{label} beside a running replacement got {told seen}"
    c.sendKeys p.pane #[.enter]
    endedWith c p "42" label
    disowned p s!"a replacement {label} has seen" (seen := true)
    leftAlone c p.pane s!"a replacement {label} has seen" p.close

/-- A slow hook of the user's holds tmux's own queue, so no hook can tell of a respawn in time.
The replacement has ended too, so no process ID shows it. The pane is still not the handle's. -/
private def lateRespawn (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  for (hook, act) in [("window-renamed", #["rename-window", "-t"]),
      ("window-layout-changed", #["split-window", "-d", "-t"]), ("pane-died", #[])] do
    let p ← c.startProgram s #["/bin/sh", "-c", if act.isEmpty then "exit 5" else "exec sleep 600"]
    let id := p.pane.id.render
    if act.isEmpty then discard p.wait
    let _ ← c.raw #["set-hook", "-g", hook, "run-shell 'sleep 1'"]
    unless act.isEmpty do discard <| c.raw (act ++ #[id, "sleep 604"])
    let _ ← c.raw #["respawn-pane", "-k", "-t", id, "/bin/sh", "-c", "echo theirs; exit 42"]
    endedWith c p "42" hook
    disowned p hook
    leftAlone c p.pane hook p.close
    let _ ← c.raw #["set-hook", "-gu", hook]
  -- The daemon does not stop before its jobs have ended.
  IO.sleep 1000

/-- {lit}`respawn-pane -E` takes the program out of its pane and starts nothing. From tmux 3.8a
the pane never reads as dead again, so a wait would not end. tmux 3.8 itself cannot be told
apart from a hang-up. The documentation names that. -/
private def emptied (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let v := c.daemon.version
  for (label, script) in [("a running program", "echo mine; exec sleep 600"),
      ("an ended program", "echo mine; exit 5")] do
    let p ← c.startProgram s #["/bin/sh", "-c", script]
    let running := label == "a running program"
    unless running do endedWith c p "5" label
    let result ← (c.raw #["respawn-pane", "-k", "-E", "-t", p.pane.id.render]).toBaseIO
    IO.sleep 300
    if v.atLeast ⟨3, 8, .stable (some 'a')⟩ then
      disowned p s!"a pane emptied of {label}"
      leftAlone c p.pane s!"a pane emptied of {label}" p.close
    else
      let wanted := if !v.atLeast (.stable 8) then
          if running then none else some (OwnedProgram.Exit.exited 5)
        else if running then some (.signaled ⟨some 1, some "HUP"⟩) else none
      let seen ← p.poll
      verify (result.isOk == v.atLeast (.stable 8) && seen == wanted)
        s!"{label} after respawn-pane -E ({told result}) reads {repr seen}"
      p.close

/-- The handle knows its program by a pane option, so it lets go of a pane without that. -/
private def unmarked (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let p ← c.startProgram s #["sleep", "600"]
  let _ ← c.raw #["set-option", "-p", "-u", "-t", p.pane.id.render, OwnedProgram.startOption]
  disowned p "a pane without the record"
  leftAlone c p.pane "a pane without the record" p.close

/-- A child that holds on to the terminal does not delay the exit. tmux mostly closes the terminal
itself when it collects the program. It does not while output waits, and then the pane only reads
as dead once the child ends too. Output that a {lit}`pipe-pane` command does not take is enough. -/
private def children (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  for blocked in [false, true] do IO.FS.withTempDir fun dir => do
    let file := dir / "child"
    let script := "trap '' HUP; sleep 600 & echo $! >\"$1\"; read go; \
      i=0; while [ $i -lt 400 ]; do i=$((i+1)); printf 'row %01000d\\n' $i; done; exit 5"
    let p ← c.startProgram s #["/bin/sh", "-c", script, "sh", file.toString]
    let id := p.pane.id.render
    if blocked then
      let _ ← c.raw #["pipe-pane", "-t", id, "exec sleep 9"]
    c.sendKeys p.pane #[.enter]
    let result ← (p.wait { timeout := if blocked then 3000 else 5000 }).toBaseIO
    let state ← c.raw #["display-message", "-p", "-t", id, "#{pane_dead}|#{pane_dead_status}"]
    let child := (← IO.FS.readFile file).trimAscii.toString
    let sent ← IO.Process.output { cmd := "kill", args := #["-KILL", child] }
    let got := match result with
      | .ok exit => toString exit
      | .error e => toString e
    verify (got == "exit status 5" && sent.exitCode == 0)
      s!"a program whose child {child} holds the terminal got {got}"
    if blocked then
      verify (state.stdout == "0|5\n".toUTF8)
        s!"tmux keeps the terminal open, got {String.fromUTF8? state.stdout}"
      -- The end of the output can still be on its way, so the exit waits for it a little.
      let asked ← IO.monoMsNow
      verify ((← p.poll) == some (.exited 5)) "a known exit, polled again"
      let took := (← IO.monoMsNow) - asked
      verify (took ≥ 450) s!"a known exit gave tmux {took} ms to read the last output"
      let output ← p.collect { lines := 1000000, bytes := 64 * 1024 * 1024 }
      verify output.truncated "output that tmux has not read is marked"
    p.close

/-- A user's {lit}`pipe-pane` command can lag behind the program. Removing the pane before the
command has read everything would cut the user's log. -/
private def piped (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  IO.FS.withTempDir fun dir => do
    let (log, ended) := (dir / "log", dir / "ended")
    let _ ← c.raw #["set-hook", "-g", "after-new-window",
      s!"pipe-pane 'until [ -e {ended} ]; do sleep 0.1; done; sleep 2.5; exec cat >{log}'"]
    let script := "i=0; while [ $i -lt 600 ]; do i=$((i+1)); \
      printf 'row %01000d\\n' $i; done; : >\"$1\"; exit 7"
    let result ← c.runProgram s #["/bin/sh", "-c", script, "sh", ended.toString] {} {}
      { timeout := 20000 }
    let _ ← c.raw #["set-hook", "-gu", "after-new-window"]
    let mut rows := 0
    for _ in [0:200] do
      IO.sleep 50
      unless ← log.pathExists do continue
      rows := (← IO.FS.readBinFile log).foldl (fun n byte => if byte == 10 then n + 1 else n) 0
      if rows == 600 then break
    verify (result.exit == .exited 7 && rows == 600)
      s!"a run whose log lags behind ended with {result.exit} and logged {rows} of 600 rows"

/-- A child that writes without a pause keeps output waiting, so tmux has the exit long before
the pane reads as dead. The exit comes all the same, and the output says that its end may be
missing. -/
private def endless (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  for _ in [0:2] do IO.FS.withTempDir fun dir => do
    let file := dir / "child"
    let script := "(trap '' HUP; ulimit -t 20; exec yes bg) & echo $! >\"$1\"; sleep 0.3; exit 7"
    let p ← c.startProgram s #["/bin/sh", "-c", script, "sh", file.toString]
    let result ← (p.wait { timeout := 5000 }).toBaseIO
    let output ← p.collect.toBaseIO
    let state ← c.raw #["display-message", "-p", "-t", p.pane.id.render,
      "#{pane_dead}|#{pane_dead_status}"]
    let child := (← IO.FS.readFile file).trimAscii.toString
    let _ ← IO.Process.output { cmd := "kill", args := #["-KILL", child] }
    p.close
    let got := match result with
      | .ok exit => toString exit
      | .error e => toString e
    verify (got == "exit status 7") s!"a program whose child writes all the time got {got}"
    let marked := output matches .ok { truncated := true, .. }
    verify (marked || state.stdout != "0|7\n".toUTF8)
      "output that tmux has not finished reading is marked"

/-- A user's {lit}`pane-died` hook can respawn the pane at the moment the program ends, before
anybody has read the exit. -/
private def replacedByHook (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let _ ← c.raw #["set-hook", "-g", "pane-died",
    "set-hook -gu pane-died ; respawn-pane /bin/sh -c 'echo theirs; exit 42'"]
  let p ← c.startProgram s #["/bin/sh", "-c", "echo mine; exit 5"]
  endedWith c p "42" "the hook's program"
  disowned p "a respawn by a hook"
  leftAlone c p.pane "a respawn by a hook" p.close

/-- A run whose pane somebody respawns while it waits has no exit to report, and the pane is
no longer its own to remove. -/
private def replacedRun (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let task ← IO.asTask (prio := .dedicated) do
    for _ in [0:300] do
      let found ← (c.raw #["list-panes", "-a", "-f", "#{m:*echo mine*,#{pane_start_command}}",
        "-F", "#{pane_id}"]).toBaseIO
      if let .ok out := found then
        let id := (String.fromUTF8! out.stdout).trimAscii.toString
        if !id.isEmpty then
          let _ ← (c.raw #["respawn-pane", "-k", "-t", id,
            "/bin/sh", "-c", "echo theirs; exit 42"]).toBaseIO
          return true
      IO.sleep 10
    return false
  let result ← (c.runProgram s #["/bin/sh", "-c", "echo mine; exec sleep 600"]).toBaseIO
  verify (task.get.toOption == some true) "the pane was respawned during the run"
  let got := match result with
    | .ok r => s!"{repr r.exit} with {repr (String.fromUTF8? r.output.bytes)}"
    | .error e => toString e
  verify (result matches .error (.stale _)) s!"a run whose pane was respawned got {got}"
  let out ← c.raw #["list-panes", "-a", "-f", "#{m:*echo theirs*,#{pane_start_command}}",
    "-F", "#{pane_id}"]
  let ids ← paneIds c
  verify (ids.length == 2 && ids.contains (String.fromUTF8! out.stdout).trimAscii.toString)
    s!"the run leaves a respawned pane, got {ids}"

/-- {lit}`terminate` signals only the program the handle started. After a respawn the pane
holds another process, which must outlive both signals. A call that read the pane's
process ID at that moment would end the newcomer instead. -/
private def replaced (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  -- A respawn without a command repeats the first one.
  for words in [#["sleep", "601"], #[]] do
    let p ← c.startProgram s #["sleep", "600"]
    let id := p.pane.id.render
    let state := do
      let out ← c.raw #["display-message", "-p", "-t", id, "#{pane_pid} #{pane_dead}"]
      return (String.fromUTF8! out.stdout).trimAscii.toString
    let first ← state
    let _ ← c.raw (#["respawn-pane", "-k", "-t", id] ++ words)
    let second ← state
    verify (second != first && second.endsWith " 0") s!"respawned from {first} to {second}"
    disowned p s!"a replacement running {words}"
    IO.sleep 300
    let last ← state
    verify (last == second) s!"the respawned program changed from {second} to {last}"
    leftAlone c p.pane s!"a replacement running {words}" p.close

/-- A scope whose pane somebody respawned has nothing left to remove. It must not report that
in place of what its body returned or raised. -/
private def replacedScope (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  for fails in [false, true] do
    let held ← IO.mkRef none
    let result ← (c.withProgram s #["sleep", "600"] fun p => do
      let _ ← c.raw #["respawn-pane", "-k", "-t", p.pane.id.render, "sleep", "601"]
      held.set (some p.pane)
      if fails then throw (Error.invalid "body") else return 7).toBaseIO
    let got := match result with
      | .ok value => toString value
      | .error e => toString e
    let expected := match result with
      | .ok value => !fails && value == 7
      | .error (.invalid "body") => fails
      | _ => false
    verify expected s!"a scope whose pane was respawned got {got}"
    let some pane ← held.get | verify false "the body ran"
    leftAlone c pane "a scope that ended" (pure ())

/-- Another client can put a pane of its own beside the program's. The handle owns one pane, so
{lit}`close` must remove that one wherever it is and spare the other. Removing the window the
start made would take the other pane with it. -/
private def sharedWindow (how : String) (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let make := fun (verb : String) (args : List String) => do
    let out ← c.raw (#[verb, "-d", "-P", "-F", "#{pane_id}"] ++ args.toArray ++ #["sleep", "602"])
    return (String.fromUTF8! out.stdout).trimAscii.toString
  let places := do
    let out ← c.raw #["list-panes", "-a", "-F", "#{session_name} #{window_id} #{pane_id}"]
    return ((String.fromUTF8! out.stdout).splitOn "\n").filter (!·.isEmpty)
  let p ← c.startProgram s #["sleep", "600"]
  let id := p.pane.id.render
  let theirs ← match how with
    | "swap" => do
      let theirs ← make "new-window" []
      let _ ← c.raw #["swap-pane", "-d", "-s", id, "-t", theirs]
      pure theirs
    | "link" => do
      let _ ← c.raw #["new-session", "-d", "-s", "other", "sleep", "603"]
      let _ ← c.raw #["link-window", "-d", "-s", id, "-t", "other:9"]
      make "split-window" ["-t", "other:9"]
    | _ => make "split-window" ["-t", id]
  let before ← places
  let beside := before.filter (·.endsWith s!"{p.window.id.render} {theirs}")
  verify (beside.length == if how == "link" then 2 else 1)
    s!"{how}: {theirs} is in the program's window, got {before}"
  verify ((← p.poll).isNone) s!"{how}: the program still runs in its pane"
  p.close
  let after ← places
  verify (after == before.filter (!·.endsWith s!" {id}"))
    s!"{how}: close of {id} went from {before} to {after}"

/-- Hooks can print to the client of a queue that starts or reads the program. A start that
took their lines for its reply would remove the pane of a program that already runs. -/
private def chatty (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let hooks := ["after-new-window", "after-set-option", "after-set-hook", "after-list-panes"]
  for hook in hooks do
    let _ ← c.raw #["set-hook", "-g", hook, "display-message -p hello"]
  let result ← (c.startProgram s #["sleep", "600"]).toBaseIO
  let got := match result with
    | .ok _ => "a handle"
    | .error e => toString e
  verify result.isOk s!"a start among hooks that print got {got}"
  let p ← TmuxIO.ofExcept result
  verify ((← p.poll).isNone) "the program runs among hooks that print"
  p.terminate
  let ended ← p.wait
  verify (ended == .signaled ⟨some 15, some "TERM"⟩) s!"SIGTERM, got {repr ended}"
  p.close
  for hook in hooks do
    let _ ← c.raw #["set-hook", "-gu", hook]
  verify ((← c.snapshot).panes.size == 1) "close removes the pane among hooks that print"

/-- A hook that fails gives the client a failing exit status after tmux did the work. A hook
that waits lets the program end before the start has read its process ID, which tmux 3.8 no
longer prints then. One on an event such as {lit}`window-linked` holds up every later hook. None
of them may fail a start or a removal, or leave a window behind. -/
private def brokenHooks (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let fails := "run-shell 'exit 1'"
  for (hook, command) in [("after-new-window", fails), ("after-set-option", fails),
      ("after-set-hook", fails), ("after-display-message", fails), ("after-list-panes", fails),
      ("after-kill-pane", fails), ("after-set-option", "run-shell 'sleep 0.3'"),
      ("window-linked", "run-shell 'sleep 0.5'"),
      ("window-layout-changed", "run-shell 'sleep 0.5'")] do
    let _ ← (c.raw #["set-hook", "-g", hook, command]).toBaseIO
    let result ← (c.startProgram s #["/bin/sh", "-c", "exit 3"]).toBaseIO
    verify result.isOk s!"a start with {hook} set to {command} got {told result}"
    let p ← TmuxIO.ofExcept result
    let ended ← p.wait
    verify (ended == .exited 3) s!"its exit with {hook} set to {command}, got {repr ended}"
    -- This hook can print between the witness and the screen, so no output is certain.
    let output ← p.collect.toBaseIO
    verify (if hook == "after-display-message" then output matches .error (.protocol _)
      else output.isOk) s!"its output with {hook} set to {command} got {told output}"
    p.close
    let _ ← (c.raw #["set-hook", "-gu", hook]).toBaseIO
    let ids ← paneIds c
    verify (ids == ["%0"]) s!"a run with {hook} set to {command} left {ids}"

/-- A program can remove its own pane, also while the start still asks for its process. That is a
pane that is gone and no fault of tmux's. -/
private def selfRemoved (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let script := "exec \"$1\" -S \"$2\" kill-pane -t \"$TMUX_PANE\""
  for slow in [false, true] do
    if slow then
      let _ ← c.raw #["set-hook", "-g", "after-display-message", "run-shell 'sleep 0.5'"]
    let result ← (c.runProgram s #["/bin/sh", "-c", script, "sh", c.executable,
      c.endpoint.path.toString]).toBaseIO
    let _ ← c.raw #["set-hook", "-gu", "after-display-message"]
    verify (result matches .error (.stale _))
      s!"a program that removes its pane, with a slow hook {slow}, got {told result}"
  let ids ← paneIds c
  verify (ids == ["%0"]) s!"a program that removes its pane left {ids}"

/-- A hook on {lit}`kill-pane` can hold up the reply longer than a removal has. The pane is gone
by then, and the run must keep the exit it read. -/
private def slowRemoval (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let _ ← c.raw #["set-hook", "-g", "after-kill-pane", "run-shell 'sleep 2'"]
  let result ← (c.runProgram s #["/bin/sh", "-c", "exit 3"]).toBaseIO
  let got := match result with
    | .ok run => toString run.exit
    | .error _ => told result
  let _ ← c.raw #["set-hook", "-gu", "after-kill-pane"]
  let ids ← paneIds c
  verify (got == "exit status 3" && ids == ["%0"]) s!"a slow removal got {got} and left {ids}"

/-- Another call can hold the connection while a program's scope ends. The removal waits for
it, and its own time starts afterwards. -/
private def busy (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let held ← IO.mkRef none
  let result ← (c.withProgram s #["sleep", "600"] fun _ => do
    let before ← c.clientCount
    held.set (some (← IO.asTask (prio := .dedicated)
      (c.raw #["run-shell", "sleep 2.5"] { timeout := 8000 }).toBaseIO))
    for _ in [0:500] do
      if (← c.clientCount) > before then break
      IO.sleep 10
    return 42).toBaseIO
  if let some task ← held.get then discard (IO.wait task)
  let got := match result with
    | .ok value => toString value
    | .error _ => told result
  let ids ← paneIds c
  verify (got == "42" && ids == ["%0"]) s!"a scope on a busy connection got {got} and left {ids}"

/-- A hook that splits every new window makes its own pane the active one. The program is still
run and read in the pane the start made, and the hook's pane stays. -/
private def splitHook (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  for split in ["split-window -h 'sleep 602'", "split-window -d 'sleep 602'"] do
    let _ ← c.raw #["set-hook", "-g", "after-new-window", split]
    let (exit, text) ← said c s #["/bin/sh", "-c", bars, "sh", "mine"] "mine|"
    verify (exit == .exited 0 && text == "mine|\n") s!"{split}: got {repr exit} and {repr text}"
    let _ ← c.raw #["set-hook", "-gu", "after-new-window"]
    let out ← c.raw #["list-panes", "-a", "-F", "#{pane_id} #{pane_start_command}"]
    let panes := ((String.fromUTF8! out.stdout).splitOn "\n").filter (!·.isEmpty)
    let left := panes.filter (!·.startsWith "%0 ")
    verify (left.length == 1 && left.all (·.contains "sleep 602"))
      s!"{split}: only the hook's pane stays, got {panes}"
    for pane in left do
      let _ ← c.raw #["kill-pane", "-t", (pane.splitOn " ").head!]

/-- Each word reaches the program as written. A shell or tmux's own parser in the path
would split the space, expand the dollar or the format, drop the empty word, or end the
command at the semicolon. A one-word program sent bare would be a shell command line. -/
private def arguments (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let (exit, text) ← said c s #["/bin/sh", "-c", bars, "sh", "a b", "$HOME", "", "x;"] "x;|"
  verify (exit == .exited 0 && text == "a b|$HOME||x;|\n") s!"literal words, got {repr text}"
  let (_, odd) ← said c s
    #["/bin/sh", "-c", bars, "sh", ";", "it's", "a\\b", "#{pane_id}", "%H,}", "~", "-x"] "-x|"
  verify (odd == ";|it's|a\\b|#{pane_id}|%H,}|~|-x|\n") s!"other syntax, got {repr odd}"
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
  -- The session's own variables reach the program without being passed again.
  let _ ← c.raw #["set-environment", "-t", s.id.render, "LT_SESSION", "from session"]
  let (_, inherited) ← said c s
    #["/bin/sh", "-c", "printf '%s\\n' \"$LT_SESSION\"; read reply"] "from session"
  verify (inherited == "from session\n") s!"session environment, got {repr inherited}"
  -- tmux replaces a session's PATH and one it is given with its client's. Only the one in the
  -- options is searched, and the program gets it.
  let paths ← IO.FS.withTempDir fun dir => do
    let file := dir / "libtmux-own-tool"
    IO.FS.writeFile file "#!/bin/sh\necho \"$# in ${PATH%%:*}\"\nread reply\n"
    IO.setAccessRights file { user := { read := true, write := true, execution := true } }
    let path := s!"{dir}:/usr/bin:/bin"
    let mut seen := []
    for argv in [#["libtmux-own-tool"], #["libtmux-own-tool", "a b"]] do
      let (_, text) ← said c s argv s!" in {dir}" { env := #[("PATH", "/"), ("PATH", path)] }
      seen := seen ++ [text == s!"{argv.size - 1} in {dir}\n"]
    let _ ← c.raw #["set-environment", "-t", s.id.render, "PATH", path]
    let (unsearched, _) ← ran c s #["libtmux-own-tool", "a b"]
    let _ ← c.raw #["set-environment", "-u", "-t", s.id.render, "PATH"]
    return (seen, unsearched)
  verify (paths.1 == [true, true]) s!"a PATH in the options, got {paths.1}"
  verify (paths.2 == .exited 1) s!"a PATH in the session, got {repr paths.2}"
  -- A program that cannot be executed ends with a status on both paths, and not the
  -- same one: tmux's for two words or more, the one of `env` for one.
  let (missing, _) ← ran c s #["libtmux-no-such-program", "x"]
  verify (missing == .exited 1) s!"program tmux could not execute, got {repr missing}"
  let (unfound, _) ← ran c s #["libtmux-no-such-program"]
  verify (unfound == .exited 127) s!"one-word program env could not find, got {repr unfound}"
  let before := (← c.snapshot).panes.size
  for bad in [#[], #[""], #["-v"]] do
    let refused ← (c.startProgram s bad).toBaseIO
    verify (refused matches .error (.invalid _)) s!"refused argv {bad}"
  verify ((← c.snapshot).panes.size == before) "a refused argv created a pane"
  -- tmux takes 16 KiB in one request, and the start needs some of it.
  let long := fun n => #["/bin/sh", "-c", "exit $((${#1} / 100))", "sh", "".pushn 'x' n]
  let (kept, _) ← ran c s (long 14900)
  verify (kept == .exited 149) s!"an argument of 14,900 bytes, got {repr kept}"
  let refused ← (c.startProgram s (long 17000)).toBaseIO
  verify (refused matches .error (.command _)) s!"an argument of 17,000 bytes got {told refused}"
  verify ((← c.snapshot).panes.size == before) "a start that tmux refused left its pane"

/-- A shell drops variables whose names are not its identifiers and sets others itself, so no
program may reach its environment through one. Every form of a start passes them like tmux. -/
private def environment (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let names := #["spring.profiles.active", "1A", "a-b", "IFS", "OPTIND", "PPID"]
  -- dash does not start at all when OPTIND is no number.
  let env := names.zip #["3", "4", "5", "6", "7", "8"]
  let expected := "3 4 5 6 7 8 |\n"
  IO.FS.withTempDir fun dir => do
    for name in ["tool", "a=b"] do
      let file := dir / name
      IO.FS.writeFile file s!"#!/usr/bin/awk -f
BEGIN \{
  n = split(\"{" ".intercalate names.toList}\", name, \" \")
  for (i = 1; i <= n; i++) printf \"%s \", ENVIRON[name[i]]
  print \"|\"; fflush(); getline line < \"-\"
}
"
      IO.setAccessRights file { user := { read := true, write := true, execution := true } }
      for more in [#[], #["x"]] do
        for path in [#[], #[("PATH", "/usr/bin:/bin")]] do
          let (exit, text) ← said c s (#[file.toString] ++ more) "|" { env := env ++ path }
          -- The output is not quoted here: `env` without a program prints every variable.
          verify (exit == .exited 0 && text == expected)
            s!"{name} {more} with {path.size} PATH did not get {env}, {exit}"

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
  -- A handle that outlives a borrowed connection cannot remove its pane. Counting the
  -- ended scope as a removed pane would report success while the pane stays.
  let escaped ← withConnection { endpoint := c.endpoint } fun guest => do
    guest.startProgram (← guest.oneSessionRef (← guest.snapshot).sessions) #["sleep", "600"]
  verify ((← escaped.close.toBaseIO) matches .error .closed) "close after the scope ended"
  let left ← c.snapshot
  verify (left.panes.size == 2) "the escaped handle's pane is still there"
  c.killPane (← c.paneRef left escaped.pane.id)

/-- Kill the fixture's daemon and wait until the kernel has closed its socket, so the
next request finds no server instead of one that is still going down. The daemon is this
process's child and stays a zombie until the scope reaps it. -/
private def stopDaemon (c : Connection) : Scenario Unit := do
  let pid := toString c.daemon.pid
  let sent ← IO.Process.output { cmd := "kill", args := #["-KILL", pid] }
  verify (sent.exitCode == 0) "signal the fixture's daemon"
  let mut gone := false
  for _ in [0:300] do
    let seen ← IO.Process.output { cmd := "ps", args := #["-o", "stat=", "-p", pid] }
    if seen.exitCode != 0 || seen.stdout.trimAscii.startsWith "Z" then
      gone := true
      break
    IO.sleep 10
  verify gone "the daemon has exited"

/-- Kill the daemon and require {lit}`Error.absent` from {lit}`withProgram`, whatever the
body does with the loss. Reporting the removal that could not be sent would hide the lost
server inside {lit}`Error.cleanup`. The one exception is a body that fails with an error of
its own, which is the caller's to see. -/
private def lostServer (body : Connection → OwnedProgram → TmuxIO Unit) (label : String)
    (own := false) (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let result ← (c.withProgram s #["sleep", "600"] fun p => do
    let (_, count) ← (stopDaemon c).run 0
    unless count == 2 do throw (Error.invalid "daemon still running")
    body c p).toBaseIO
  let expected := match result with
    | .error .absent => !own
    | .error (.cleanup (some (.invalid reason)) issues) =>
      own && reason == "the body's own" && issues.size == 1
    | _ => false
  verify expected s!"{label} after the daemon was lost got {told result}"

/-- The ways a body can meet a lost daemon. -/
private def lostServers : List (Connection → Scenario Unit) := [
  lostServer (fun _ p => discard <| p.wait { timeout := 3000 }) "a wait",
  lostServer (fun _ _ => pure ()) "a body that sent nothing",
  lostServer (fun _ p => discard p.poll.toBaseIO) "a body that ignored the error",
  lostServer (fun c p => do discard p.poll.toBaseIO; discard c.snapshot) "another request",
  lostServer (fun _ p => do
    discard p.poll.toBaseIO
    throw (.invalid "the body's own")) "a body's own error" (own := true)]

/-- Require {lit}`Error.absent` from every call on a handle whose daemon is out of reach, and
from the calls that start another program. -/
private def unreachable (c : Connection) (s : SessionRef) (p : OwnedProgram) (label : String) :
    Scenario Unit := do
  let results : List (String × Except Error Unit) := [
    ("poll", ← (discard p.poll).toBaseIO),
    ("wait", ← (discard (p.wait { timeout := 3000 })).toBaseIO),
    ("collect", ← (discard p.collect).toBaseIO),
    ("terminate", ← p.terminate.toBaseIO),
    ("close", ← p.close.toBaseIO),
    ("a second close", ← p.close.toBaseIO),
    ("startProgram", ← (discard (c.startProgram s #["true"])).toBaseIO),
    ("runProgram", ← (discard (c.runProgram s #["true"])).toBaseIO),
    ("withProgram", ← (c.withProgram s #["true"] fun _ => pure ()).toBaseIO)]
  for (call, result) in results do
    verify (result matches .error .absent) s!"{call} {label} got {told result}"

/-- Every call reports a killed daemon alike, the first to find it gone and those after. -/
private def lostCalls (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let p ← c.startProgram s #["sleep", "600"]
  stopDaemon c
  unreachable c s p "on a killed daemon"

/-- A daemon that ends while it holds a request cuts the client off halfway, which tmux
reports in other words than a socket without a listener. -/
private def cutOff (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let p ← c.startProgram s #["sleep", "600"]
  let pid := toString c.daemon.pid
  let _ ← IO.Process.output { cmd := "kill", args := #["-STOP", pid] }
  let before ← c.clientCount
  let reading ← IO.asTask (prio := .dedicated) (p.wait { timeout := 60000 }).toBaseIO
  for _ in [0:500] do
    if (← c.clientCount) > before then break
    IO.sleep 10
  verify ((← c.clientCount) > before) "a reading is under way"
  IO.sleep 500
  let _ ← IO.Process.output { cmd := "kill", args := #["-KILL", pid] }
  let result ← TmuxIO.ofIO (IO.ofExcept reading.get)
  verify (result matches .error .absent) s!"a reading cut off by the loss got {told result}"

/-- The socket path can disappear or come to name another daemon while the first one still
runs. The program is out of reach either way, its pane stays on its daemon, and the other
daemon is left alone. -/
private def otherSocket (c : Connection) : Scenario Unit := do
  for taken in [false, true] do
    IO.FS.withTempDir fun dir => do
      let path := dir / "s"
      IO.FS.hardLink c.endpoint.path path
      let label := if taken then "with another daemon on the socket" else "without its socket"
      let (_, count) ← (withPrivateServer { command := cat } fun other =>
        withConnection { endpoint := ⟨path⟩ } fun guest => (do
          let s ← guest.oneSessionRef (← guest.snapshot).sessions
          let p ← guest.startProgram s #["sleep", "600"]
          IO.FS.removeFile path
          if taken then IO.FS.hardLink other.endpoint.path path
          unreachable guest s p label
          verify ((← other.snapshot).panes.size == 1) "the other daemon is left alone"
          : Scenario Unit).run 0 : TmuxIO (Unit × Nat))
      modify (· + count)
    let left ← c.snapshot
    verify (left.panes.size == 2) "the pane is still on its daemon"
    for pane in left.panes do
      if pane.id.render != "%0" then c.killPane (← c.paneRef left pane.id)

/-- {lit}`Error.absent` from the body says nothing about this handle's daemon when another
connection raised it. The pane is still there and must be removed, or every such body
would leave a window behind. -/
private def otherAbsent (c : Connection) : Scenario Unit := do
  let s ← c.oneSessionRef (← c.snapshot).sessions
  let result ← (c.withProgram s #["sleep", "600"] fun _ =>
    (throw .absent : TmuxIO Unit)).toBaseIO
  verify (result matches .error .absent) "the body's error comes back"
  let panes := (← c.snapshot).panes.size
  verify (panes == 1) s!"a body's unrelated Error.absent left {panes - 1} pane behind"

/-- A client that runs {lit}`script` in place of a request with the word {lit}`verb`. The
script can call {lit}`real`, the real client. Every other request goes through unchanged. -/
private def client (dir : System.FilePath) (tmux verb script : String) : IO String := do
  let file := dir / "client"
  let real := "'" ++ tmux.replace "'" "'\\''" ++ "'"
  IO.FS.writeFile file s!"#!/bin/sh
real() \{ {real} \"$@\"; }
for arg; do
  if [ \"$arg\" = {verb} ]; then
    {script}
  fi
done
exec {real} \"$@\"
"
  IO.setAccessRights file { user := { read := true, write := true, execution := true } }
  return file.toString

/-- A client that runs {lit}`script` in place of the request that removes a pane. -/
private def removalClient (dir : System.FilePath) (tmux script : String) : IO String :=
  client dir tmux "if-shell" s!"case \"$*\" in *kill-pane*) {script};; esac"

/-- A client that runs {lit}`new-window` and then {lit}`next` with tmux's reply in
{lit}`$out`. -/
private def newWindowClient (dir : System.FilePath) (tmux next : String) : IO String :=
  client dir tmux "new-window" s!"out=$(real \"$@\" 2>/dev/null); {next}"

/-- The panes that still run a placeholder, and whether each is dead. -/
private def waiting (c : Connection) : TmuxIO (List String) := do
  let out ← c.raw #["list-panes", "-a", "-f", "#{m:*LIBTMUX_PROGRAM=*,#{pane_start_command}}",
    "-F", "#{pane_id} #{pane_dead}"]
  return ((String.fromUTF8! out.stdout).splitOn "\n").filter (!·.isEmpty)

/-- A start that loses the reply to {lit}`new-window` finds its pane by the name of the
placeholder. When it cannot ask for that either, the placeholder ends by itself. One that slept
for good would keep one more window per lost reply. -/
private def lostReply (c : Connection) : Scenario Unit := do
  let start := fun (verb next : String) => IO.FS.withTempDir fun dir => do
    let client ← client dir c.executable verb s!"real \"$@\" >/dev/null 2>&1; {next}; exit 1"
    (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
      let s ← guest.oneSessionRef (← guest.snapshot).sessions
      discard <| guest.startProgram s #["sleep", "600"] {} { timeout := 1000 }).toBaseIO
  let found ← start "new-window" ":"
  verify (found matches .error (.command _)) s!"a start without its reply got {told found}"
  let left ← waiting c
  verify (left.isEmpty && (← c.snapshot).windows.size == 1)
    s!"a start without its reply left {left}"
  -- After the first such request every request of this client loses its reply.
  let result ← start "new-window ] || [ -e \"$0.cut\"" ": >\"$0.cut\""
  verify (result matches .error (.cleanup (some (.command _)) _))
    s!"a start that cannot ask got {told result}"
  let left ← waiting c
  verify (left.length == 1 && left.all (·.endsWith " 0"))
    s!"expected one running placeholder to find, got {left}"
  verify ((← c.snapshot).windows.size == 2) "the window without a handle exists"
  -- One second of timeout and two of margin, then tmux closes the window.
  for _ in [0:60] do
    if (← c.snapshot).windows.size == 1 then break
    IO.sleep 100
  let after ← c.snapshot
  verify (after.windows.size == 1 && (← waiting c).isEmpty)
    s!"the placeholder still holds {after.windows.size - 1} window after six seconds"

/-- A caller can cancel while a hook of the user's holds up the reply to {lit}`new-window`. The
hook has moved a pane of the user's into the new window. Only the start's own pane goes. -/
private def cancelledStart (c : Connection) : Scenario Unit := do
  let _ ← c.raw #["new-session", "-d", "-s", "logs", "sleep", "701"]
  let _ ← c.raw #["split-window", "-d", "-t", "logs:", "sleep", "702"]
  let panes := do
    let out ← c.raw #["list-panes", "-a", "-F", "#{pane_id} #{pane_pid}"]
    return ((String.fromUTF8! out.stdout).splitOn "\n").mergeSort
  let before ← panes
  let _ ← c.raw #["set-hook", "-g", "after-new-window",
    "join-pane -d -s logs:.1 ; wait-for held"]
  let token ← CancelToken.new
  let task ← IO.asTask (prio := .dedicated) do
    for _ in [0:300] do
      if let .ok (_ :: _) := ← (waiting c).toBaseIO then
        token.cancel
        return true
      IO.sleep 10
    return false
  let cancelling := { endpoint := c.endpoint, executable := c.executable }
  let result ← (withConnection cancelling fun guest => do
    let sessions := (← guest.snapshot).sessions.filter (·.name == "main")
    discard <| guest.startProgram (← guest.oneSessionRef sessions) #["sleep", "600"] {}
      { cancel := some token }).toBaseIO
  verify (task.get.toOption == some true) "the placeholder ran before the cancellation"
  verify (result matches .error (.cancelled _)) s!"a cancelled start got {told result}"
  let after ← panes
  let _ ← c.raw #["wait-for", "-S", "held"]
  verify (after == before) s!"a cancelled start turned the panes {before} into {after}"

/-- A hook of the user's can open a pane whose command quotes the command of the new window, or
repeats it. A start that loses tmux's reply removes its own pane only, and no pane when it cannot
tell which one is its own. The line tmux prints first tells it, also when a cancellation ends the
client before the hook does. -/
private def copiedStart (c : Connection) : Scenario Unit := do
  let quoting := "sh -c 'exec sleep 777' 'log of #{pane_start_command}'"
  let cases := [("quotes", quoting, false, 1), ("repeats", "#{pane_start_command}", false, 2),
    ("repeats", "#{pane_start_command}", true, 1)]
  for (label, words, cancels, wanted) in cases do
    let hook := "run-shell -C \"split-window -b -d -t '#{pane_id}' " ++ words ++ "\""
    let _ ← c.raw #["set-hook", "-g", "after-new-window",
      if cancels then hook ++ " ; wait-for held" else hook]
    let token ← CancelToken.new
    let task ← IO.asTask (prio := .dedicated) do
      for _ in [0:if cancels then 300 else 0] do
        if let .ok ids := ← (paneIds c).toBaseIO then if ids.length == 3 then break
        IO.sleep 10
      -- tmux has written the line by now. Its client still has to print it.
      if cancels then IO.sleep 1000
      token.cancel
    let result ← IO.FS.withTempDir fun dir => do
      let lossy ← client dir c.executable "new-window" "real \"$@\" >/dev/null 2>&1; exit 1"
      let executable := if cancels then c.executable else lossy
      (withConnection { endpoint := c.endpoint, executable } fun guest => do
        let s ← guest.oneSessionRef (← guest.snapshot).sessions
        discard <| guest.startProgram s #["sleep", "600"] {}
          { timeout := 9000, cancel := if cancels then some token else none }).toBaseIO
    let _ := task.get
    let out ← c.raw #["list-panes", "-a", "-F", "#{pane_id} #{pane_start_command}"]
    if cancels then let _ ← c.raw #["wait-for", "-S", "held"]
    let left := ((String.fromUTF8! out.stdout).splitOn "\n").filter fun row =>
      !row.isEmpty && !row.startsWith "%0 "
    let named := match result with
      | .error (.command _) => wanted == 1 && !cancels
      | .error (.cancelled _) => cancels
      | .error (.cleanup (some (.command _)) _) => wanted == 2
      | _ => false
    verify (named && left.length == wanted && (words != quoting || left.all (·.contains "log of")))
      s!"a start beside a hook that {label} its command got {told result} and left {left}"
    let _ ← c.raw #["set-hook", "-gu", "after-new-window"]
    for id in (← paneIds c).filter (· != "%0") do discard <| c.raw #["kill-pane", "-t", id]

/-- Another client can put a program of its own into the new pane before the start puts one there,
at once or while a hook holds up the start. That pane is theirs. The start fails and names it. -/
private def takenStart (c : Connection) : Scenario Unit := do
  let take := "respawn-pane -k sh -c 'echo theirs; exec sleep 888'"
  for (hook, act, retained) in [("after-new-window", take, "off"), ("after-set-option",
      "if-shell -F '#{m:*remain-on-exit-format*,#{hook_arguments}}' \"" ++ take ++ "\"", "on")] do
    let _ ← c.raw #["set-hook", "-g", hook, act]
    let s ← c.oneSessionRef (← c.snapshot).sessions
    let result ← (c.startProgram s #["sleep", "600"]).toBaseIO
    let _ ← c.raw #["set-hook", "-gu", hook]
    let out ← c.raw #["list-panes", "-a", "-f", "#{!=:#{pane_id},%0}", "-F",
      "#{pane_id} #{pane_dead} #{remain-on-exit} #{pane_start_command}"]
    let left := (String.fromUTF8! out.stdout).trimAscii.toString
    let id := (left.takeWhile (· != ' ')).toString
    let named := match result with
      | .error (.cleanup (some (.stale gone)) issues) => gone == id && issues.any (·.contains id)
      | _ => false
    verify (named && left == s!"{id} 0 {retained} sh -c \"echo theirs; exec sleep 888\"")
      s!"a start whose pane was taken by {hook} got {told result} and left {left}"
    let _ ← c.raw #["kill-pane", "-t", id]

/-- Before 3.8 tmux dies, with every session on it, when a {lit}`run-shell` job prints or fails for
a client that has gone. Nothing the library asks the daemon's shell may do that when the caller
gives up on the request. -/
private def survives (c : Connection) : Scenario Unit := do
  let _ ← c.raw #["new-session", "-d", "-s", "work", "sleep", "701"]
  let sessions := do
    return String.fromUTF8! (← c.raw #["list-sessions", "-F", "#{session_name}"]).stdout
  let before ← sessions
  IO.FS.withTempDir fun dir => do
    let busy := dir / "busy"
    let giveUp := fun (work : RequestOptions → TmuxIO Unit) => do
      let token ← CancelToken.new
      let task ← IO.asTask (prio := .dedicated) do
        for _ in [0:800] do
          if ← busy.pathExists then break
          IO.sleep 5
        token.cancel
      let result ← (work { timeout := 9000, cancel := some token }).toBaseIO
      let _ := task.get
      let seen ← busy.pathExists
      -- The shell ends half a second after it was seen.
      IO.sleep 700
      if seen then IO.FS.removeFile busy
      return (seen && result matches .error (.cancelled _), told result)
    let s ← c.oneSessionRef ((← c.snapshot).sessions.filter (·.name == "main"))
    let p ← c.startProgram s #["sleep", "600"]
    -- The daemon's shell reports a start as a client of its own, so a hook can hold it up.
    let held := s!"#\{m:*{OwnedProgram.originOption}*,#\{hook_arguments}}"
    let _ ← c.raw #["set-hook", "-g", "after-set-option",
      s!"if-shell -F '{held}' \"run-shell 'echo >{busy}; sleep 0.5'\""]
    let (ended, got) ← giveUp fun request => do
      let _ ← c.startProgram s #["sleep", "600"] {} request
    verify ended s!"a start given up while the daemon's shell runs got {got}"
    let now ← sessions
    verify (now == before) s!"a start given up left the sessions {now}"
    let _ ← c.raw #["set-hook", "-gu", "after-set-option"]
    let slow := p.started.map (· ++ s!"$(echo >{busy}; sleep 0.5)")
    let (ended, got) ← giveUp fun request =>
      { p with started := slow }.terminate (request := request)
    verify ended s!"terminate given up while the daemon's shell runs got {got}"
    let now ← sessions
    verify (now == before) s!"terminate given up left the sessions {now}"
    verify ((← p.wait) == .signaled ⟨some 15, some "TERM"⟩) "the signal was sent all the same"
    p.close
    let ids ← paneIds c
    verify (ids.length == 2) s!"the calls given up left {ids}"

/-- A removal goes on when the caller cancels only while it is under way, with the token of the
request or by cancelling its own task. -/
private def cancelledRemoval (c : Connection) : Scenario Unit := do
  let scope := fun (guest : Connection) (s : SessionRef) (request : RequestOptions) =>
    guest.withProgram s #["sleep", "600"] (fun _ => pure ()) {} request
  let run := fun (guest : Connection) (s : SessionRef) (request : RequestOptions) =>
    discard <| guest.runProgram s #["true"] {} {} request
  for (label, work, byTask) in
      [("a scope", scope, false), ("a run", run, false), ("a task", scope, true)] do
    let result ← IO.FS.withTempDir fun dir => do
      let removing := dir / "removing"
      let client ← removalClient dir c.executable s!": >'{removing}'; sleep 0.5"
      let token ← CancelToken.new
      let task ← IO.asTask (prio := .dedicated) (withConnection
        { endpoint := c.endpoint, executable := client } fun guest => do
          work guest (← guest.oneSessionRef (← guest.snapshot).sessions)
            { cancel := some token }).toBaseIO
      for _ in [0:1000] do
        if ← removing.pathExists then break
        IO.sleep 10
      verify ((← paneIds c).length == 2) s!"{label}: the removal is under way"
      if byTask then IO.cancel task else token.cancel
      TmuxIO.ofIO (IO.ofExcept task.get)
    let ids ← paneIds c
    verify (result matches .ok () && ids == ["%0"])
      s!"{label} cancelled during the removal got {told result} and left {ids}"

/-- A daemon can die between the reply to {lit}`new-window` and the queue that starts the
program. The start then has a pane to remove and no daemon to ask. A daemon that is
shutting down can also let the client succeed with nothing printed. -/
private def lostStart (reply : String) (c : Connection) : Scenario Unit := do
  let next := s!"kill -KILL {c.daemon.pid}; sleep 0.5; {reply}; exit 0"
  let result ← IO.FS.withTempDir fun dir => do
    let client ← newWindowClient dir c.executable next
    (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
      let s ← guest.oneSessionRef (← guest.snapshot).sessions
      return told (← (guest.startProgram s #["sleep", "600"]).toBaseIO)).toBaseIO
  verify (result.toOption == some (toString Error.absent))
    s!"a start that lost its daemon got {result.toOption}"

/-- A daemon that is shutting down lets a client succeed with nothing printed. A reading without
a reply has to report the daemon as lost then. -/
private def emptyReply (c : Connection) : Scenario Unit := do
  let die := s!"case \" $* \" in *' -t '*) kill -KILL {c.daemon.pid}; sleep 0.5; exit 0;; esac"
  let result ← IO.FS.withTempDir fun dir => do
    let client ← client dir c.executable "list-panes" die
    (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
      let s ← guest.oneSessionRef (← guest.snapshot).sessions
      let p ← guest.startProgram s #["sleep", "600"]
      return told (← p.poll.toBaseIO)).toBaseIO
  verify (result.toOption == some (toString Error.absent))
    s!"a reading without a reply got {result.toOption}"

/-- A client script that replaces every word matching the shell {lit}`pattern` and then sends
the request. -/
private def replacing (pattern word : String) : String := s!"n=$#
    while [ $n -gt 0 ]; do
      word=$1; shift
      case $word in {pattern}) word={word};; esac
      set -- \"$@\" \"$word\"; n=$((n-1))
    done
    real \"$@\"; exit"

/-- The word that records a program, as a shell pattern. -/
private def record : String := "'" ++ OwnedProgram.startRecord ++ "'"

/-- A start can fail once its pane exists: before it starts the program, after it did, after
the program ended or because the system has no room for a process. It has not read a process ID
then, and must still remove the pane. -/
private def failedStart (c : Connection) : Scenario Unit := do
  let noRoom := s!"prlimit --pid {c.daemon.pid} --nproc=1: || exit 9; real \"$@\"; exit"
  let root := (← IO.Process.output { cmd := "id", args := #["-u"] }).stdout.trimAscii == "0"
  -- The first queue leaves the command out of the record, and the second one never arrives.
  let partly := s!"case \" $* \" in
      *' respawn-pane '*) {replacing record "'#{pane_pid} '"};;
      *' if-shell '*) exit 9;;
    esac"
  let sleeps := #["sleep", "600"]
  let cases := [("before the program started", "respawn-pane", "exit 1", sleeps),
    ("after the program started", "respawn-pane", "real \"$@\" >/dev/null; exit 1", sleeps),
    ("after the program ended", "respawn-pane", "real \"$@\" >/dev/null; sleep 0.5; exit 1",
      #["sh", "-c", "exit 3"]),
    ("with half a record", "display-message", partly, sleeps)] ++
    -- Only Linux has `prlimit`, and the limit does not bind root.
    if System.Platform.isOSX || root then []
    else [("without room for a process", "respawn-pane", noRoom, sleeps)]
  for (label, verb, script, argv) in cases do
    let result ← IO.FS.withTempDir fun dir => do
      let client ← client dir c.executable verb script
      (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
        let s ← guest.oneSessionRef (← guest.snapshot).sessions
        discard <| guest.startProgram s argv).toBaseIO
    verify (result matches .error (.command _) | .error (.uncertain ..))
      s!"a start that failed {label} got {told result}"
    let ids ← paneIds c
    verify (ids == ["%0"]) s!"a start that failed {label} left {ids}"

/-- tmux gives up on a FORMAT after 100 ms, as when the machine holds it up, and then leaves
the rest out. A check cut short says nothing about the pane. {lit}`close` must say so and
stay open for another attempt, instead of leaving a pane that nobody will remove. -/
private def cutShort (c : Connection) : Scenario Unit := do
  let script := "n=$#
    while [ $n -gt 0 ]; do
      word=$(printf '%s' \"$1\" | sed 's/#{.*}//')
      shift; set -- \"$@\" \"$word\"; n=$((n-1))
    done
    real \"$@\"; exit"
  IO.FS.withTempDir fun dir => do
    let client ← removalClient dir c.executable script
    let (_, count) ← (withConnection { endpoint := c.endpoint, executable := client } fun guest =>
      (do
        let s ← guest.oneSessionRef (← guest.snapshot).sessions
        let p ← guest.startProgram s #["sleep", "600"]
        for _ in [0:2] do
          let result ← p.close.toBaseIO
          verify (result matches .error (.protocol _)) s!"a check cut short got {told result}"
        verify ((← p.poll).isNone) "the program still runs in its pane"
        c.killPane (← c.paneRef (← c.snapshot) p.pane.id)
        : Scenario Unit).run 0 : TmuxIO (Unit × Nat))
    modify (· + count)

/-- A busy machine can hold tmux up once. Nothing has happened to the pane then, so a start still
learns when its process started, and a reading, the output and a signal still get through. -/
private def cutOnce (c : Connection) : Scenario Unit := do
  let all := "#{.*}"
  let recorded := (OwnedProgram.recordedId.replace ".*" "[.][*]")
  let uses : List (String × String × (OwnedProgram → TmuxIO Bool)) := [
    ("respawn-pane", recorded, fun p => return p.started.isSome),
    ("respawn-pane", "#{==:#{pane_start_command}.*}", fun p => return (← p.poll).isNone),
    ("list-panes", all, fun p => return (← p.poll).isNone),
    ("capture-pane", all, fun p => return (← p.collect).bytes == "ready\n".toUTF8),
    ("if-shell", all, fun p => do
      p.terminate
      return (← p.wait) == .signaled ⟨some 15, some "TERM"⟩)]
  for (verb, cut, use) in uses do IO.FS.withTempDir fun dir => do
    let flag := dir / "cut"
    let client ← client dir c.executable verb s!"[ -e '{flag}' ] && \{ rm '{flag}'; n=$#
      while [ $n -gt 0 ]; do
        word=$(printf '%s' \"$1\" | sed 's|{cut}||')
        shift; set -- \"$@\" \"$word\"; n=$((n-1))
      done; }"
    let result ← (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
      let s ← guest.oneSessionRef (← guest.snapshot).sessions
      if verb == "respawn-pane" then IO.FS.writeFile flag ""
      guest.withProgram s #["/bin/sh", "-c", "echo ready; exec sleep 600"] fun p => do
        let _ ← c.waitForText (← c.paneRef (← c.snapshot) p.pane.id) "ready"
        if verb != "respawn-pane" then IO.FS.writeFile flag ""
        return (← use p, ← flag.pathExists)).toBaseIO
    verify (result.toOption == some (true, false)) s!"{verb} cut off once got {told result}"

/-- A pane that cannot be removed must not cost the caller what the program gave. The report
keeps it beside the handle, which can try the removal again. -/
private def reported (c : Connection) : Scenario Unit := do
  IO.FS.withTempDir fun dir => do
    let flag := dir / "blocked"
    let client ← removalClient dir c.executable s!"test -e '{flag}' && exit 9"
    let (_, count) ← (withConnection { endpoint := c.endpoint, executable := client } fun guest =>
      (do
        let s ← guest.oneSessionRef (← guest.snapshot).sessions
        IO.FS.writeFile flag ""
        let run ← guest.runProgramReport s #["/bin/sh", "-c", "exit 7"]
        verify (run.body.toOption.map (·.exit) == some (.exited 7) && run.cleanup.isSome)
          s!"a run whose pane stays got {told run.body} and {run.cleanup.map toString}"
        let scope ← guest.withProgramReport s #["sleep", "600"] fun _ => return 42
        verify (scope.body.toOption == some 42 && scope.cleanup.isSome)
          s!"a scope whose pane stays got {told scope.body} and {scope.cleanup.map toString}"
        let plain ← (guest.runProgram s #["/bin/sh", "-c", "exit 7"]).toBaseIO
        let named := match plain with
          | .error (.cleanup none issues) => issues.any (·.contains "exit status 7") &&
            issues.any (·.startsWith "remove %")
          | _ => false
        verify named s!"a run without a report got {told plain}"
        IO.FS.removeFile flag
        run.program.close
        scope.program.close
        let ids ← paneIds guest
        verify (ids.length == 2) s!"two handles removed their panes, left {ids}"
        for id in ids.filter (· != "%0") do discard <| guest.raw #["kill-pane", "-t", id]
        : Scenario Unit).run 0 : TmuxIO (Unit × Nat))
    modify (· + count)

/-- tmux can also give up while it records or reports a start. The start then completes the
record and reads it once more. Where that is impossible, nothing tells the program from another
client's, so the pane stays and the error names it. -/
private def cutRecord (c : Connection) : Scenario Unit := do
  for (label, script, whole) in [
      ("a record without its command", replacing record "'#{pane_pid} '", true),
      ("an unprinted record", replacing "libtmux-*-program-start}" "gone", true),
      ("an unprinted start time", replacing "'p='*" "true", true),
      ("no record", replacing record "''", false)] do
    IO.FS.withTempDir fun dir => do
      let client ← client dir c.executable "respawn-pane" script
      let (_, count) ← (withConnection { endpoint := c.endpoint, executable := client }
        fun guest => (do
          let s ← guest.oneSessionRef (← guest.snapshot).sessions
          let result ← (guest.startProgram s #["sleep", "600"]).toBaseIO
          let left := (← paneIds guest).filter (· != "%0")
          match result with
          | .ok p =>
            verify whole s!"{label}: a start without a record gave a handle"
            p.terminate
            let ended ← p.wait
            verify (ended == .signaled ⟨some 15, some "TERM"⟩) s!"{label}: got {repr ended}"
            p.close
          | .error e =>
            verify (!whole && e matches .cleanup .. && left.length == 1 &&
                left.all ((toString e).contains ·))
              s!"{label}: got {told result} and left {left}"
            for id in left do discard <| guest.raw #["kill-pane", "-t", id]
          let ids ← paneIds guest
          verify (ids == ["%0"]) s!"{label}: left {ids}"
          : Scenario Unit).run 0 : TmuxIO (Unit × Nat))
      modify (· + count)

/-- tmux can give up on both reports of a start and then on an identity check. The daemon is
there all the same, so the start must remove its pane and the connection must stay usable. -/
private def unreported (c : Connection) : Scenario Unit := do
  let (result, left) ← IO.FS.withTempDir fun first => IO.FS.withTempDir fun second => do
    let asked := first / "asked"
    let cut := s!"[ -e '{asked}' ] && \{ echo 'unknown command: lt-1-3.7_1_' >&2; exit 1; }"
    let checked ← client first c.executable "run-shell" cut
    let client ← client second checked "display-message"
      (s!": >'{asked}'; " ++ replacing "libtmux-*-program-start}" "gone")
    (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
      let s ← guest.oneSessionRef (← guest.snapshot).sessions
      let result := told (← (guest.startProgram s #["sleep", "600"]).toBaseIO)
      return (result, (← (paneIds guest).toBaseIO).toOption) : TmuxIO (String × Option _))
  verify (left == some ["%0"]) s!"a start that tmux did not report got {result} and left {left}"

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

/-- A program can print between two commands of the library's. The flag belongs to the rows that
are returned, not to those of a moment before. -/
private def growing (c : Connection) : Scenario Unit := do
  let output ← IO.FS.withTempDir fun dir => do
    let more := s!"real -S \"$2\" send-keys -t %1 Enter; i=0
      until real -S \"$2\" capture-pane -p -t %1 | grep -q last || [ $i -gt 200 ]; do
        sleep 0.05; i=$((i+1)); done"
    let client ← client dir c.executable "capture-pane" more
    (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
      let s ← guest.oneSessionRef (← guest.snapshot).sessions
      let rows := "echo first; read go; i=0; while [ $i -lt 300 ]; do i=$((i+1)); \
        echo row $i; done; \
        echo last; read go"
      guest.withProgram s #["/bin/sh", "-c", rows] fun p => do
        let _ ← c.waitForText (← c.paneRef (← c.snapshot) p.pane.id) "first"
        p.collect { lines := 5 }).toBaseIO
  let got := output.map fun output => (String.fromUTF8? output.bytes, output.truncated)
  let right := match got with
    | .ok (some text, truncated) => truncated && text.contains "last" && !text.contains "first"
    | _ => false
  verify right s!"rows printed just before a reading, got {told output}, {repr got.toOption}"

/-- An exit that has been read is the program's, whatever a later reading gives. Here the pane
keeps its terminal open for a {lit}`pipe-pane` command, and every reading after the exit fails. -/
private def keptExit (c : Connection) : Scenario Unit := do
  let _ ← c.raw #["set-hook", "-g", "after-new-window", "pipe-pane 'exec sleep 3'"]
  let next := "[ -e \"$0.seen\" ] && exit 9; out=$(real \"$@\")
    case $out in *2:77,*) : >\"$0.seen\";; esac; printf '%s\\n' \"$out\"; exit 0"
  let result ← IO.FS.withTempDir fun dir => do
    let client ← client dir c.executable "list-panes" next
    (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
      let s ← guest.oneSessionRef (← guest.snapshot).sessions
      let script := "i=0; while [ $i -lt 600 ]; do i=$((i+1)); \
        printf 'row %01000d\\n' $i; done; exit 77"
      let result ← guest.runProgram s #["/bin/sh", "-c", script] {} {} { timeout := 20000 }
      return (result.exit, ← (dir / "client.seen").pathExists)).toBaseIO
  let _ ← c.raw #["set-hook", "-gu", "after-new-window"]
  verify (result.toOption == some (.exited 77, true))
    s!"an exit read before a failure got {told result}"

/-- A program can end just before the time limit of a run. Its exit has been read then, so a slow
reading of the output must not cost it. -/
private def justInTime (c : Connection) : Scenario Unit := do
  let result ← IO.FS.withTempDir fun dir => do
    let client ← client dir c.executable "capture-pane" "sleep 1.2"
    (withConnection { endpoint := c.endpoint, executable := client } fun guest => do
      let s ← guest.oneSessionRef (← guest.snapshot).sessions
      guest.withProgram s #["/bin/sh", "-c", "exit 7"] fun p => do
        let _ ← p.wait
        OwnedProgram.outcome p (← Internal.budget { timeout := 1000 }) {}).toBaseIO
  verify (result.toOption.map (·.exit) == some (.exited 7))
    s!"a run that ended just in time got {told result}"

/-- Sessions and panes as tmux lists them, to compare the server before and after. -/
private def listing (c : Connection) : TmuxIO String := do
  let sessions ← c.raw #["list-sessions", "-F", "#{session_id} #{session_windows}"]
  let panes ← c.raw #["list-panes", "-a", "-F",
    "#{session_id} #{window_id} #{pane_id} #{pane_pid} #{pane_dead}"]
  return String.fromUTF8! sessions.stdout ++ String.fromUTF8! panes.stdout

/-- A daemon older than the first release of {lit}`program-owned` is refused before any
command, so its sessions and panes stay as they were. On a newer daemon the record
claims tmux 3.6 while the real server would accept every command, so only the gate
stands between the call and a new pane. The handle names the fixture's own pane: without
the gate, {lit}`terminate` would signal its program and {lit}`close` would remove it. -/
private def refusal (c : Connection) : Scenario Unit := do
  let before ← c.snapshot
  let s ← c.oneSessionRef before.sessions
  let old : Connection := if c.supports .programOwned then
    { c with daemon := { c.daemon with version := .stable 6 } } else c
  verify (!old.supports .programOwned && !old.supports .programArgv) "older daemon is eligible"
  let listed ← listing c
  let feature := UnsupportedFeature.capability .programOwned
  refused c (old.startProgram s #["true"]) feature
  refused c (old.runProgram s #["true"]) feature
  refused c (old.withProgram s #["true"] fun _ => pure ()) feature
  refused c (old.runProgramReport s #["true"]) feature
  refused c (old.withProgramReport s #["true"] fun _ => pure ()) feature
  let held : OwnedProgram :=
    ⟨← c.onePaneRef before.panes, ← c.oneWindowRef before.windows, old, "", 0, none,
      ← IO.mkRef false⟩
  refused c held.poll feature
  refused c held.wait feature
  refused c held.collect feature
  refused c held.terminate feature
  refused c held.close feature
  let now ← listing c
  verify (now == listed) s!"a refused call changed {repr listed} to {repr now}"
  let after ← c.snapshot
  verify (after.sessions.size == 1 && after.sessions.all (·.id == s.id)) "session survives"

/-- Live owned-program tests on the daemon selected by the runner. Every daemon runs the
refusal. Only a daemon that runs programs goes on to the rest. -/
public def programs : Suite Unit := do
  let able ← IO.mkRef false
  scenario fun c => do
    able.set (c.supports .programOwned)
    refusal c
  if ← able.get then
    for work in [exits, chatty, brokenHooks, selfRemoved, slowRemoval, busy, splitHook, detached,
        identified, namespaced, children, piped, endless, replaced,
        replacementEnded, remembered, lateRespawn, emptied,
        unmarked, replacedByHook, replacedRun, replacedScope, sharedWindow "split",
        sharedWindow "swap", sharedWindow "link", otherAbsent, lostCalls, cutOff, otherSocket,
        lostReply, cancelledStart, copiedStart, takenStart, survives, cancelledRemoval, failedStart,
        cutShort, cutOnce, reported, cutRecord, unreported, lostStart "printf '%s\\n' \"$out\"",
        lostStart ":", emptyReply, arguments, environment, cleanup, bounded, growing, keptExit,
        justInTime] ++ lostServers do
      scenario work

end Tests
