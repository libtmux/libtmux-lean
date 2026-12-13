/-! A separate owner checks what the test client actually changed, including a socket
replacement between qualification and dispatch. Run under {lit}`scripts/Live.lean`. -/

open System

/-- Use a short client deadline even while waiting for an owned server to start. -/
private def call (cmd : String) (args : Array String) : IO String :=
  IO.Process.run { cmd := "timeout", args := #["-k", "1", "4", cmd] ++ args }

/-- Compare the complete printed reply, including the final newline. -/
private def check (actual expected : String) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"expected {repr expected}, got {repr actual}")

/-- Issue one argv request on the owner's already running server with startup disabled. -/
private abbrev Client := Array String → IO String
/-- Keep the foreground server handle until its exit status has been collected. -/
private abbrev Daemon := IO.Process.Child { stdin := .null, stdout := .null }

/-- Poll only the retained child. A zero budget performs a single liveness check. -/
private def exited (daemon : Daemon) (ms : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    if (← daemon.tryWait).isSome then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 20
  return false

/-- Require survival throughout the borrowed scope, then stop only this owner's retained child. -/
private def stop (daemon : Daemon) : IO Unit := do
  if ← exited daemon 0 then throw (IO.userError "borrower stopped the daemon")
  daemon.kill
  if ← exited daemon 4000 then return
  discard (call "kill" #["-KILL", toString daemon.pid])
  let done ← exited daemon 2000
  throw (IO.userError s!"daemon required SIGKILL, reaped {done}")

/-- Check the daemon PID and first pane ID before exposing an independent witness to the test. -/
private def server (exe : String) (socket : FilePath) (body : Client → IO Unit) : IO Unit := do
  let daemon : Daemon ← IO.Process.spawn {
    cmd := exe, stdin := .null, stdout := .null
    args := #["-u", "-D", "-f", "/dev/null", "-S", socket.toString] }
  let request : Client := fun args => call exe (#["-u", "-N", "-S", socket.toString] ++ args)
  try
    let deadline := (← IO.monoMsNow) + 4000
    repeat
      match ← (request #["display-message", "-p", "#{pid}"]).toBaseIO with
      | .ok pid =>
        check pid s!"{daemon.pid}\n"
        break
      | .error e =>
        if (← IO.monoMsNow) ≥ deadline then throw e
        IO.sleep 20
    check (← request #["new-session", "-d", "-P", "-F", "#{pane_id}", "exec cat"]) "%0\n"
    body request
  finally stop daemon

/-- Replace a socket at dispatch or reject only the cleanup stage of a borrowed paste. -/
private def wrapper (dir : FilePath) : IO FilePath := do
  let file := dir / "client"
  -- The last exec preserves the client's process identity during the forced race.
  IO.FS.writeFile file "#!/bin/sh
set -eu
for arg; do
  if [ \"$MODE\" = cleanup ] && [ \"$arg\" = delete-buffer ]; then
    printf 'cleanup refused\\n' >&2
    exit 23
  fi
  if [ \"$arg\" = select-pane ]; then
    mv -T \"$SWAP/staged\" \"$SWAP/address\"
  fi
done
exec \"$CLIENT\" \"$@\"
"
  discard (call "chmod" #["700", file.toString])
  return file

/--
Detect hook side effects during qualification and check both servers after swapping reused IDs.
-/
private def witness (dir : FilePath) (peer : Option String) : IO Unit := do
  let exe := (← IO.FS.realPath (← call "which" #["tmux"]).trimAscii.toString).toString
  let ["tmux", release] := (← call exe #["-V"]).trimAscii.toString.splitOn " "
    | throw (IO.userError "missing tmux release")
  let unsupported := release == "3.3"
  if unsupported && peer.isNone then throw (IO.userError "3.3 requires a newer client")
  let client := (← IO.FS.realPath (peer.getD exe)).toString
  let expected := if peer.isNone then release else if release == "3.8a" then "3.8" else "3.8a"
  check (← call client #["-V"]) s!"tmux {expected}\n"
  IO.println s!"Borrowing with client {expected}, daemon {release}"
  let address := (dir / "address").toString
  let gate ← wrapper dir
  let borrow := fun mode => do
    let child ← IO.Process.spawn {
      cmd := "timeout", env := #[("CLIENT", some client), ("SWAP", some dir.toString),
        ("MODE", some mode)]
      args := #["-k", "2", "15", ".lake/build/bin/tmuxTests", "borrow", mode, address,
        gate.toString, release, expected] }
    if (← child.wait) != 0 then throw (IO.userError s!"borrow failed in {mode}")
  server exe (dir / "a") fun a => do
    discard (call "ln" #[(dir / "a").toString, address])
    if !unsupported && release != "3.3a" then
      let before ← a #["list-windows", "-F", "#{window_layout}"]
      let bad ← IO.Process.output {
        cmd := "timeout"
        args := #["-k", "1", "4", exe, "-N", "-S", (dir / "a").toString,
          "select-layout", "-t", "@0", "missing-checksum"] }
      unless bad.exitCode == 1 && bad.stderr.contains "layout" &&
          bad.stderr.contains "missing-checksum" do
        throw (IO.userError s!"unexpected native layout refusal {bad.stderr}")
      check (← a #["list-windows", "-F", "#{window_layout}"]) before
    let config := dir / "invalid.conf"
    IO.FS.writeFile config "set-option -g @invalid \"\\377\\200\"\n"
    discard (a #["source-file", config.toString])
    for scope in [#["-g"], #["-t", "$0"]] do
      discard (a (#["set-hook"] ++ scope ++
        #["after-display-message", "set-option -g @fired yes"]))
      borrow (if unsupported then "old" else "identity")
      check (← a #["show-options", "-gqv", "@fired"]) ""
      check (← a #["list-sessions", "-F", "#{session_id}"]) "$0\n"
      discard (a #["display-message", "-t", "%0", "-p", "positive"])
      check (← a #["show-options", "-gqv", "@fired"]) "yes\n"
      discard (a (#["set-hook", "-u"] ++ scope ++ #["after-display-message"]))
      discard (a #["set-option", "-gu", "@fired"])
    if unsupported then
      IO.println s!"3.3 refused under {client}"
      return
    if release == "3.8a" then
      -- Only the test owner may reclaim the buffer after the simulated refusal.
      borrow "cleanup"
      let [name, ""] := (← a #["list-buffers", "-F", "#{buffer_name}"]).splitOn "\n"
        | throw (IO.userError "expected exactly one retained buffer")
      unless name.startsWith "libtmux-" do throw (IO.userError "unexpected buffer")
      check (← a #["show-buffer", "-b", name]) "retained"
      discard (a #["delete-buffer", "-b", name])
      check (← a #["list-buffers"]) ""
      IO.println "Successful paste survived a separate cleanup refusal"
    server exe (dir / "b") fun b => do
      discard (call "ln" #[(dir / "b").toString, (dir / "staged").toString])
      discard (b #["select-pane", "-t", "%0", "-T", "replacement"])
      borrow "swap"
      discard (call "test" #[address, "-ef", (dir / "b").toString])
      check (← a #["list-panes", "-F", "#{pane_title}"]) "original-only\n"
      check (← b #["list-panes", "-F", "#{pane_title}"]) "replacement\n"
      check (← a #["list-clients"]) ""
      check (← b #["list-clients"]) ""
      IO.println "Replacement untouched, borrowed daemons alive"

/--
Check the private sandbox before starting either daemon. An optional path selects
a second client. Expect 3.8 against 3.8a and 3.8a against the other releases.
-/
def main (args : List String) : IO Unit := do
  if args.length > 1 then throw (IO.userError "expected at most one alternate client")
  let dir := (← IO.getEnv "TMPDIR").getD ""
  unless !dir.isEmpty && (← IO.getEnv "TMUX_TMPDIR") == some dir &&
      (← IO.getEnv "LIBTMUX_TEST_SANDBOX") == some dir do
    throw (IO.userError "expected a private test sandbox")
  for key in ["TMUX", "TMUX_PANE", "LIBTMUX_SOCKET", "LIBTMUX_SOCKET_NAME",
      "LIBTMUX_SOCKET_PATH", "LIBTMUX_TEST_TMUX"] do
    if (← IO.getEnv key).isSome then throw (IO.userError s!"inherited {key}")
  IO.FS.withTempDir fun root => witness root args.head?
