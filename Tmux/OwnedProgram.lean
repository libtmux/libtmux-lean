module

public import Tmux.Options
import all Tmux.Scope
import all Tmux.Capture

/-! Start one program in a pane that the call creates, learn how it ended, read a bounded
part of what it printed and remove the pane. tmux keeps the exit status on a pane retained
by {lit}`remain-on-exit`. Every call here requires tmux 3.7 or newer and raises
{lit}`Error.unsupported` on an older daemon before it sends a command. -/

public section
namespace Tmux

/-- One program started by {lit}`Connection.startProgram` in a pane that call created.
The handle owns that pane and the window made to hold it, and nothing else on the server.
tmux keeps the pane after the program exits so its status and screen stay readable until
{lit}`OwnedProgram.close` removes it.

A respawn of the pane puts another program in place of this one, and the pane is no longer
the handle's. From then on {lit}`close` leaves it alone and every other call raises
{lit}`Error.stale`, also when the replacement has ended. One case goes unnoticed from tmux 3.8.
A respawn with the same command, or with none, cannot be told apart once the replacement has
closed the pane's terminal or ended. Unless a call on the handle came before that, it then takes
what the pane holds for its own program: it returns that exit and output, and {lit}`close` removes
the pane. On tmux 3.8 itself this includes a pane that {lit}`respawn-pane -E` left empty. It reads
as hung up, or as still running when the program had ended before. From 3.8a such a pane counts as
respawned.

The start records the program in the pane option {lit}`@libtmux-program-start`. The handle knows
its program by that option, so a pane on which another client changes or unsets it counts as
respawned too. Nothing reads {lit}`@libtmux-program-origin`, a second option on the pane, after
the start.

Before tmux 3.8 a hook can end the daemon when a call is cancelled or runs out of time. It does so
when a {lit}`run-shell` job of the hook prints or fails after that call's client has gone. What the
library itself runs in the daemon does not.

The daemon that holds the program can go out of reach: it ends, its socket disappears or
another daemon takes the socket. The call that finds this out raises {lit}`Error.absent`,
and so does every later call on the handle. {lit}`Error.absent` does not say that the pane
is gone, because a daemon without its socket still runs. A daemon that runs but does not
answer is not lost. The call then raises {lit}`Error.deadline`, or {lit}`Error.cleanup`
with it inside when the daemon still holds the client's output open.

versionadded: 0.3.0 -/
structure OwnedProgram where
  /-- Only a start that armed retention before the program ran can issue a handle. -/
  private mk ::
  /-- The pane created for the program. Use it to send input or read the screen. -/
  pane : PaneRef
  /-- The window created to hold the pane. tmux removes a window with its last pane, so this
  one goes with the pane unless another client put a pane of its own there. -/
  window : WindowRef
  /-- The connection that created the pane and checks every later request. -/
  private parent : Connection
  /-- The start command of the placeholder that held the pane until the program started. -/
  private holder : String
  /-- The process ID tmux reported for the program in the command queue that started it.
  {lit}`OwnedProgram.terminate` signals no other. 0 while a start has not read it. -/
  private birth : Nat
  /-- When that process started, as the daemon's system reports it. A process ID is reused and
  a start time is not. {name}`Option.none` when the daemon found no child with that ID, as
  when the program had already ended. -/
  private started : Option String
  /-- Set once the pane is known to be gone or no longer the program's, so a second close
  sends nothing. -/
  private released : IO.Ref Bool

namespace OwnedProgram

/-- The signal that ended a program, as far as tmux's report identifies it. tmux prints
a number on Linux and a name where the platform has {lit}`sys_signame`, such as macOS.
Both fields are present for the signals numbered alike on those platforms, such as
{lit}`TERM` and {lit}`KILL`.

versionadded: 0.3.0 -/
structure Signal where
  /-- Signal number. {name}`Option.none` when tmux gave a name with a platform-specific
  number. -/
  number : Option Nat
  /-- Upper-case name without {lit}`SIG`. {name}`Option.none` when tmux gave a number
  whose name differs between platforms. -/
  name : Option String
deriving Repr, DecidableEq

/-- How an owned program ended.

versionadded: 0.3.0 -/
inductive Exit where
  /-- The program returned this status, from 0 to 255. A program that could not be
  executed has one too: 1 from tmux for two words or more, and 127 from {lit}`sh` for one
  word it did not find. -/
  | exited (status : Nat)
  /-- A signal ended the program, so it returned no status. -/
  | signaled (signal : Signal)
deriving Repr, DecidableEq

/-- The status of a program that returned one. -/
def Exit.status? : Exit → Option Nat
  | .exited status => some status
  | .signaled _ => none

/-- The signal of a program that a signal ended. -/
def Exit.signal? : Exit → Option Signal
  | .exited _ => none
  | .signaled signal => some signal

/-- Where and how to start an owned program.

versionadded: 0.3.0 -/
structure Options where
  /-- Name for the created window. Omit to let tmux name it. -/
  name : Option String := none
  /-- Working directory for the program. Omit to use the session's. -/
  directory : Option System.FilePath := none
  /-- Variables added to the session's environment for the program. Without a {lit}`PATH` here
  the program gets the one of this process, because tmux replaces the session's with that. -/
  env : Array (String × String) := #[]
deriving Repr

/-- How much output {lit}`OwnedProgram.collect` returns.

versionadded: 0.3.0 -/
structure Limits where
  /-- Rows of history to read above the visible screen. tmux itself keeps at most the
  session's {lit}`history-limit` rows. -/
  lines : Nat := 2000
  /-- Largest result in bytes. The end of the output is kept. -/
  bytes : Nat := 1024 * 1024
deriving Repr

/-- Text read from the program's pane, with rows the program never used removed from
the end.

versionadded: 0.3.0 -/
structure Output where
  /-- Rows as tmux prints them, each ending with a line feed. A row wider than the pane
  is joined again. -/
  bytes : ByteArray
  /-- Whether {name}`Limits` left out earlier rows or bytes, or the last rows may be missing
  because the program has ended and tmux has not closed its terminal yet. {name}`Bool.false` does
  not say that every row is here. tmux discards the oldest ones beyond the session's
  {lit}`history-limit`, those that the program or another client clears, and those that scroll off
  on the alternate screen, which full-screen programs use. Nothing shows how many. -/
  truncated : Bool

/-- Decode the rows as UTF-8. Invalid text raises {name}`Error.decode`. -/
def Output.text (output : Output) : Except Error String :=
  Internal.text "capture-pane" output.bytes

/-- What {lit}`Connection.runProgram` learns about a program that ended.

versionadded: 0.3.0 -/
structure Result where
  /-- How the program ended. -/
  exit : Exit
  /-- What it printed, within the requested limits. -/
  output : Output

/-- What a scope around a program gave and what became of its pane. The outcome survives a
removal that failed.

versionadded: 0.3.0 -/
structure Report (α : Type) where
  /-- What the body returned or raised. {lit}`Error.absent` takes the place of an error that
  only reports the lost daemon. -/
  body : Except Error α
  /-- The handle of the program. While {lit}`cleanup` names an error,
  {lit}`OwnedProgram.close` tries the removal again. -/
  program : OwnedProgram
  /-- Why the pane could not be removed, or {name}`Option.none` when the handle has nothing
  left to remove. -/
  cleanup : Option Error

/-- The body's value, or one error for both failures. A pane that could not be removed gives
{name}`Error.cleanup` with the body's error inside, or {name}`Error.absent` when the daemon is
out of reach and the body has no error of its own. -/
def Report.result (report : Report α) : Except Error α :=
  match report.cleanup, report.body with
  | none, body => body
  | some .absent, .ok _ | some .absent, .error .absent => .error .absent
  | some issue, body =>
    .error (.cleanup (match body with | .error e => some e | .ok _ => none)
      #[s!"remove {report.program.pane.id.render}: {issue}"])

/-- Name an exit in words, such as {lit}`exit status 7` or {lit}`signal 15 (TERM)`. -/
instance : ToString Exit where
  toString
    | .exited status => s!"exit status {status}"
    | .signaled ⟨some number, some name⟩ => s!"signal {number} ({name})"
    | .signaled ⟨some number, none⟩ => s!"signal {number}"
    | .signaled ⟨none, name⟩ => s!"signal {name.getD "unknown"}"

end OwnedProgram
end Tmux
end

namespace Tmux.OwnedProgram
open Internal

/-- Signals with the same number on Linux, macOS and the BSDs. -/
def portable : List (Nat × String) :=
  [(1, "HUP"), (2, "INT"), (3, "QUIT"), (4, "ILL"), (5, "TRAP"), (6, "ABRT"), (8, "FPE"),
   (9, "KILL"), (11, "SEGV"), (13, "PIPE"), (14, "ALRM"), (15, "TERM")]

/-- Read tmux's {lit}`pane_dead_signal`, which is a decimal number or a name in either
case, with or without {lit}`SIG`. -/
def Signal.ofReport (report : String) : Signal :=
  match decimal? report with
  | some number => ⟨some number, (portable.find? (·.1 == number)).map (·.2)⟩
  | none =>
    let upper := report.toUpper
    let name := if upper.startsWith "SIG" then (upper.drop 3).toString else upper
    ⟨(portable.find? (·.2 == name)).map (·.1), some name⟩

/-- Read {lit}`pane_dead_status` and {lit}`pane_dead_signal`. tmux fills one of them once
it has collected the program. Two empty fields mean it has not, even on a dead pane. -/
def Exit.ofFields (status signal : String) : Except Error (Option Exit) :=
  if !status.isEmpty then
    match decimal? status 255 with
    | some code => .ok (some (.exited code))
    | none => .error (.decode ⟨"pane_dead_status", 0, "exit status from 0 to 255", 0⟩)
  else if !signal.isEmpty then .ok (some (.signaled (Signal.ofReport signal)))
  else .ok none

/-- Give tmux two words or more, because it hands a single word to a shell as a command
line. A one-word program runs through {lit}`env`, which replaces itself with it. So does every
program that gets a {lit}`PATH` of its own, because tmux replaces one that is passed to it with
the calling client's. A shell would drop or change some of the program's variables. {lit}`env`
sets a variable for a name with {lit}`=`, so {lit}`nice` starts such a program and leaves its
priority as it is. -/
def direct (argv : Array String) (path : Option String := none) : Except Error Program := do
  let some executable := argv[0]? | throw (.invalid "empty program argument vector")
  if executable.isEmpty then throw (.invalid "empty program name")
  if argv.any (·.contains '\x00') then throw (.invalid "NUL in a program argument")
  if argv.size > 1 && path.isNone then
    return ← Program.checked executable (argv.extract 1 argv.size)
  -- `env` reads a leading dash as an option, and a lone one even after `--`.
  if executable.startsWith "-" then
    throw (.invalid "a program name cannot start with '-' for one word or with a PATH")
  let set := (path.map ("PATH=" ++ ·)).toArray
  let named := if executable.contains '=' then #["nice", "-n", "0"] ++ argv else argv
  Program.checked "/usr/bin/env" (set ++ named)

/-- Holds the new pane open until retention is armed. The respawn replaces it at once. Its
variable has no other use than to tell it from every other command, for a start that loses tmux's
reply and has to find its pane. tmux prints these words as they are, because none needs quotes. It
ends by itself after {lit}`seconds`, in case that start cannot ask. -/
def placeholder (name seconds : Nat) : Array String :=
  #["/usr/bin/env", s!"LIBTMUX_PROGRAM={name}", "sleep", toString seconds]

/-- A condition that holds while the pane runs the placeholder {lit}`holder`. It compares the
whole start command, because a user's own command can contain that text. -/
def holding (holder : String) : String := "#{==:#{pane_start_command}," ++ holder ++ "}"

/-- Whether a client's message says that the daemon ended while the request ran. -/
def serverExited (f : Failure) : Bool :=
  let text := (String.fromUTF8? f.stderr).getD ""
  text.startsWith "server exited" || text.startsWith "lost server"

/-- Raise {name}`Error.absent` in place of any error that comes from losing the daemon. The
first request to find it gone fails in several ways: no listener, no socket, another daemon
on the socket, or a client cut off halfway. Every later one fails because the connection is
closed. {name}`Error.closed` is left for a scope that ended. -/
def reach (c : Connection) (action : TmuxIO α) : TmuxIO α := do
  match ← action.toBaseIO with
  | .ok value => return value
  | .error e =>
    let cut := match e with
      | .command f | .uncertain f _ => serverExited f
      | _ => false
    throw (if cut || (← c.lost.get) then .absent else e)

/-- Check that {lit}`r` belongs to an open connection, under the rule of {name}`reach`. -/
def owned (c : Connection) {k : Kind} (r : Ref k) : TmuxIO Unit := reach c (checkRef c r)

/-- Text that no other line of a reply contains. The library puts it in front of the line it
reads, because a hook can print lines of its own before and after that line. -/
def freshMark : BaseIO String := return s!"libtmux-{← IO.rand 0 0x7FFFFFFFFFFFFFFF}-"

/-- Where {lit}`mark` stands in a reply, at or after {lit}`start`. -/
def markAt (mark : String) (bytes : ByteArray) (start : Nat := 0) : Option Nat := Id.run do
  let mark := mark.toUTF8
  for place in [start:bytes.size] do
    if Protocol.stripPrefixAt mark bytes place then return some place
  return none

/-- For each {lit}`mark` in a reply, the bytes that follow it on its line, with the line feed. A
line without one was cut off and could name another pane, so it does not count. -/
def marked (mark : String) (bytes : ByteArray) : Array ByteArray := Id.run do
  let mut lines := #[]
  let mut stop := 0
  while true do
    let some place := markAt mark bytes stop | break
    let start := place + mark.utf8ByteSize
    stop := start
    while stop < bytes.size && bytes[stop]! != 10 do stop := stop + 1
    if stop < bytes.size then lines := lines.push (bytes.extract start (stop + 1))
  return lines

/-- The first of the lines {name}`marked` gives. -/
def afterMark (mark : String) (bytes : ByteArray) : Option ByteArray := (marked mark bytes)[0]?

/-- Send a command queue under the rule of {name}`reach`. A reply with {lit}`mark` counts
whatever the client's exit status is, because a user's hook that fails sets that status. Every
queue sent here prints. A daemon that is shutting down lets its clients succeed without running
their commands, so a reply with nothing in it makes this check the daemon again. -/
def send (c : Connection) (b : Budget) (items : Array (Array String)) (effect : Bool)
    (target : String) (mark : Option String := none)
    (partly : Option (IO.Ref ByteArray) := none) : TmuxIO ByteArray := reach c do
  let bytes ← execute c b items effect (some target) (partly := partly)
    (answered := fun bytes => mark.any fun mark => (afterMark mark bytes).isSome)
  if bytes.isEmpty then probeEndpoint c b
  return bytes

/-- Pane option that holds the process ID and the start command of the program, as tmux
printed them right after the start. {lit}`ownership` compares it with the pane. -/
def startOption : String := "@libtmux-program-start"

/-- The value of {name}`startOption`. One command prints and stores both parts, so nothing comes
between them, not even a hook that waits. -/
def startRecord : String := "#{pane_pid} #{pane_start_command}"

/-- A FORMAT that prints {lit}`1` or {lit}`0` for a condition. tmux gives up on a FORMAT
after 100 ms and leaves out the rest. A condition alone can read as either answer then, and
this one prints nothing. -/
def digit (condition : String) : String := "#{?" ++ condition ++ ",1,0}"

/-- A condition that holds while the pane holds the program the handle started. tmux keeps the
pane's ID when somebody respawns the pane, so the ID proves nothing. A respawn gives the pane
another process ID, but tmux 3.8 prints none once the pane's terminal is closed. Only the start
command is left to compare then, and a respawn without a command keeps it. From 3.8 tmux also
runs {lit}`pane-created` hooks for a respawn. One on this pane could note it, but it would hide
the user's own hook and wait behind any hook that holds tmux's queue, so the start sets none.
From 3.8a a pane emptied with {lit}`respawn-pane -E` names no terminal, while one whose terminal
is closed still does. tmux then never reports an end, so that pane does not hold the program. -/
def held : String :=
  let recorded := "#{" ++ startOption ++ "}"
  "#{&&:#{pane_tty},#{?pane_pid,#{==:" ++ recorded ++ "," ++ startRecord ++ "},\
    #{==:#{s/^[0-9]* //:" ++ recorded ++ "},#{pane_start_command}}}}"

/-- A FORMAT for the process ID in {name}`startOption`. -/
def recordedId : String := "#{s/ .*//:#{" ++ startOption ++ "}}"

/-- A condition that holds while the pane holds a process with the recorded ID, whatever became
of the rest of the record. It can only confirm the program: tmux 3.8 may print no ID. -/
def same : String := "#{&&:#{pane_pid},#{==:#{pane_pid}," ++ recordedId ++ "}}"

/-- A FORMAT that is {lit}`1` while {name}`held` holds and {lit}`0` otherwise. -/
def ownership : String := digit held

/-- The counterpart of {name}`ownership` for a start that failed. The pane then holds the
placeholder {lit}`holder`, the program or, when tmux could not start a process, none at all. tmux
3.7 prints that last case as process {lit}`-1`. The record of the program can be incomplete
then. -/
def leftover (holder : String) : String :=
  let empty := "#{&&:#{!:#{pane_dead}},#{||:#{!:#{pane_pid}},#{==:#{pane_pid},-1}}}"
  digit ("#{||:" ++ holding holder ++ ",#{||:" ++ held ++ ",#{||:" ++ same ++ "," ++ empty ++ "}}}")

/-- One observation of the owned pane. -/
structure Reading where
  /-- Whether the pane still holds the program the handle started, by {name}`ownership`. -/
  own : Bool
  /-- Whether tmux has closed the pane's terminal. -/
  dead : Bool
  /-- {lit}`pane_dead_status`, empty until an exit status is collected. -/
  status : String
  /-- {lit}`pane_dead_signal`, empty unless a signal ended the program. -/
  signal : String
  /-- Rows of history above the visible screen. -/
  history : Nat
  /-- Whether somebody's {lit}`pipe-pane` command gets the output. -/
  piped : Bool

/-- The fields of one {name}`Reading` after the first, each framed by its byte count. -/
def fields : Format.Schema .panes (PaneId × (Bool → Reading)) :=
  (fun id dead status signal history piped =>
      (id, fun own => ⟨own, dead, status, signal, history, piped⟩)) <$>
    Format.paneId <*> Format.paneDead <*>
    Format.stringField (.ofString "pane_dead_status") <*>
    Format.stringField (.ofString "pane_dead_signal") <*>
    Format.natField (.ofString "history_size") <*>
    Format.boolField (.ofString "pane_pipe")

/-- The FORMAT of the pane's own row, which starts with {lit}`mark` and the digit of
{name}`ownership`. -/
def row (mark : String) : String := mark ++ ownership ++ fields.render

/-- Decode the reply to {name}`row`. tmux prints the row of an existing pane and an error
for a missing one, so a reply without the row is no answer about the pane. -/
def Reading.ofRow (pane : PaneId) (mark : String) (bytes : ByteArray) (limit : Nat) :
    Except Error Reading := do
  let some line := afterMark mark bytes | throw (.protocol "no row for the owned pane")
  let own := Protocol.stripPrefixAt "1".toUTF8 line 0
  unless own || Protocol.stripPrefixAt "0".toUTF8 line 0 do
    throw (.protocol "expected 0 or 1 before the owned pane's row")
  let #[(seen, reading)] ← fields.decode (line.extract 1 line.size) { bytes := limit }
    | throw (.protocol "expected one row for the owned pane")
  unless seen == pane do throw (.protocol "another pane answered the exit reading")
  return reading own

/-- Ask once more when a reply is not whole. On a busy machine tmux can give up on a FORMAT, which
says nothing about the pane. Only for requests that change nothing. -/
def askAgain (ask : TmuxIO α) : TmuxIO α := do
  match ← ask.toBaseIO with
  | .error (.protocol _) | .error (.decode _) => ask
  | answer => TmuxIO.ofExcept answer

/-- Read the pane's own row. A missing pane raises {name}`Error.stale`, and so does a pane
that no longer holds the handle's program. Its window never holds another pane unless somebody
adds one, and the filter drops those. -/
def read (c : Connection) (b : Budget) (pane : PaneRef) : TmuxIO Reading := do
  TmuxIO.ofExcept (fields.validate c.daemon.version)
  let id := pane.id.render
  let reading ← askAgain do
    let mark ← freshMark
    let list := #["list-panes", "-t", id, "-f", "#{==:#{pane_id}," ++ id ++ "}", "-F", row mark]
    let bytes ← send c b #[list] false id mark
    TmuxIO.ofExcept (Reading.ofRow pane.id mark bytes b.stdoutLimit)
  unless reading.own do throw (.stale pane.id.render)
  return reading

/-- The program has ended once tmux has collected it, whether the pane reads as dead or not. -/
def Reading.exit (reading : Reading) : Except Error (Option Exit) :=
  Exit.ofFields reading.status reading.signal

/-- Print history and screen and then the pane's own row. tmux runs the three commands without
reading anything in between, so the row belongs to exactly these rows: how much history was there,
whether the program had ended and whether it still was the handle's. Unlike
{name}`Internal.capture` this accepts a dead pane, which is where the output of a finished program
is. -/
def screen (c : Connection) (b : Budget) (pane : PaneRef) (lines : Nat) :
    TmuxIO (ByteArray × Reading) := askAgain do
  let id := pane.id.render
  let names := #["after-capture-pane", "after-display-message"]
  let mark ← freshMark
  let say := fun (text : String) => #["display-message", "-p", "-t", id, text]
  let items := hookChecks names id ++ #[say "pane=#{pane_id}",
    captureArgs id { joinWrapped := true, history := lines }, say (row mark)]
  let bytes ← send c b items false id mark
  let body ← TmuxIO.ofExcept (afterHooks bytes names)
  let grid ← TmuxIO.ofExcept (afterHeader body ("pane=" ++ id ++ "\n"))
  let some stop := markAt mark grid | throw (.protocol "no row after the screen")
  let last := grid.extract stop grid.size
  let reading ← TmuxIO.ofExcept (Reading.ofRow pane.id mark last b.stdoutLimit)
  unless reading.own do throw (.stale id)
  return (grid.extract 0 stop, reading)

/-- Drop the blank rows below the last used one and keep the end of what is left. A cut
starts at a row when a whole row fits, and never inside a UTF-8 sequence. -/
def bound (grid : ByteArray) (limits : Limits) (dropped : Bool) : Output := Id.run do
  let mut stop := grid.size
  while stop > 0 && grid[stop - 1]! == 10 do stop := stop - 1
  let rows := if stop == 0 then ByteArray.empty else grid.extract 0 (stop + 1)
  if rows.size ≤ limits.bytes then return ⟨rows, dropped⟩
  let cut := rows.size - limits.bytes
  let mut start := cut
  while start < rows.size && rows[start - 1]! != 10 do start := start + 1
  if start == rows.size then
    -- No row fits. Keep the end of the last one.
    start := cut
    while start < rows.size && start < cut + 3 && rows[start]! &&& 0xC0 == 0x80 do
      start := start + 1
  return ⟨rows.extract start rows.size, true⟩

/-- Shell commands that set {lit}`$o` to the parent and the start time of the process
{lit}`$p`, or leave no start time in it when there is no such process. Linux answers from
{lit}`/proc` in clock ticks, macOS through {lit}`ps` in seconds. A program chooses its
own name, which {lit}`/proc` prints in parentheses, so the fields are counted after the last
closing one. tmux runs these commands, because a process ID means something only in the
daemon's own PID namespace. The daemon shares a socket with this process, so both run on the same
kernel. -/
def originScript : String :=
  if System.Platform.isOSX then
    "set -- $(LC_ALL=C TZ=UTC0 ps -o ppid= -o lstart= -p $p); o=$*; "
  else
    "set -f; s=; { while IFS= read -r l; do s=$l; done </proc/$p/stat; } 2>/dev/null; \
      set -- ${s##*)}; o=\"$2 ${20}\"; "

/-- Pane option in which the daemon's own system reports a start: the process ID, its parent and
its start time. -/
def originOption : String := "@libtmux-program-origin"

/-- Quote a word for {lit}`sh`. -/
def shellWord (word : String) : String := "'" ++ word.replace "'" "'\\''" ++ "'"

/-- Shell commands that store what {name}`originScript` finds for the recorded process in
{name}`originOption` of the pane {lit}`target`. Nothing may come back through the client that
asked. That client can be gone by then, and before 3.8 tmux dies when a {lit}`run-shell` job
prints or fails for a client that is gone. So {lit}`if-shell` runs these commands, which drops
their output, and they set the option as a client of their own. On Linux this client is the program
the daemon runs from and uses the daemon's own path to its socket. On macOS it is the one this
connection uses. tmux reads the commands as a FORMAT first. They take their part of the 16 KiB that
tmux accepts in one request, so they are short. -/
def reportOrigin (c : Connection) (target : String) : String :=
  let text := Internal.literalFormat
  let client := if System.Platform.isOSX then
      text s!"{shellWord c.executable} -S {shellWord c.endpoint.path.toString}"
    else text "cd /proc/$PPID/cwd; /proc/$PPID/exe -S " ++ "#{q:socket_path}"
  s!"p={recordedId}; " ++ text originScript ++ client ++
    text (s!" if-shell -F -t {target} \"#\{==:#\{pid},$PPID}\" " ++
      s!"\"set-option -p -t {target} {originOption} '$p $o'\"")

/-- Read the parent and the start time {name}`originScript` found. Only a child of the daemon can
be the program. {name}`Option.none` means that no such process was found. -/
def startOfOrigin (daemon : Nat) (line : ByteArray) : Option String := do
  let parent :: date := ((← String.fromUTF8? line).trimAscii.toString.splitOn " ") | none
  let started := " ".intercalate date
  guard (decimal? parent == some daemon && !started.isEmpty)
  -- `terminate` puts this text into a script of its own.
  guard (started.all fun c => c.isAlphanum || c == ' ' || c == ':')
  return started

/-- Refuse a daemon older than the first release of {lit}`program-owned`. Every entry
point of the program run starts here, before it sends a command. -/
def gate (c : Connection) : TmuxIO Unit :=
  TmuxIO.ofExcept (c.daemon.version.require .programOwned)

/-- Refuse an older daemon, a released handle, a closed scope and a handle from another
connection. -/
def live (p : OwnedProgram) : TmuxIO Connection := do
  gate p.parent
  if ← p.released.get then throw (.stale p.pane.id.render)
  owned p.parent p.pane
  return p.parent

/-- Keep the answer that the pane is gone or holds another program. From tmux 3.8 that can look
like the handle's own program again once the other one has ended. -/
def sticky (p : OwnedProgram) (action : TmuxIO α) : TmuxIO α := do
  match ← action.toBaseIO with
  | .error (.stale id) =>
    if id == p.pane.id.render then p.released.set true
    throw (.stale id)
  | answer => TmuxIO.ofExcept answer

/-- One exit reading under a budget shared with the caller's other steps. tmux can know the exit
while output still waits to be read. It then reads on and leaves the terminal open until every
child that holds it has ended. So a known exit waits for the terminal to close, but for no more
than half a second or half the time that is left.

tmux also leaves it open while a user's {lit}`pipe-pane` command has output to read, and removing
the pane throws that output away. A {lit}`patient` caller, which may remove the pane next, gives
the command the whole budget.

An exit that was read is the program's, so it is returned whatever becomes of the later readings.
Only a cancellation and a lost daemon are raised all the same. -/
def observe (p : OwnedProgram) (b : Budget) (patient := false) : TmuxIO (Option Exit) := sticky p do
  let c ← live p
  let mut reading ← read c b p.pane
  let some exit ← TmuxIO.ofExcept reading.exit | return none
  let now ← IO.monoMsNow
  let rest := { b with untilMs := now + min 500 ((b.untilMs - now) / 2) }
  let mut delay := 20
  while !reading.dead do
    let b := if patient && reading.piped then b else rest
    if (← IO.monoMsNow) ≥ b.untilMs then break
    pause b.untilMs delay b.cancel
    if reading.piped then delay := min (delay * 2) 100
    match ← (read c b p.pane).toBaseIO with
    | .ok next => reading := next
    | .error e => if e matches .cancelled _ | .absent then throw e else break
  return some exit

/-- Poll until the program has ended. The first reading is immediate. Later ones back
off to ten a second, each costing one tmux client. -/
def await (p : OwnedProgram) (b : Budget) : TmuxIO Exit := do
  let mut delay := 10
  repeat
    b.check "wait for exit"
    if let some exit ← observe p b (patient := true) then return exit
    pause b.untilMs delay b.cancel
    delay := min (delay * 2) 100
  throw (.protocol "wait ended without a result")

/-- Read the output under a budget shared with the caller's other steps. When tmux knows the
exit but has not closed the terminal, the last rows may still wait to be read. -/
def gather (p : OwnedProgram) (b : Budget) (limits : Limits) : TmuxIO Output := sticky p do
  let (grid, reading) ← screen (← live p) b p.pane limits.lines
  let unread := !reading.dead && (← TmuxIO.ofExcept reading.exit).isSome
  return bound grid limits (unread || reading.history > limits.lines)

/-- Wait for the program and read its output. The budget ends the wait. A program can end just
before that, so reading the output has two seconds of its own. -/
def outcome (p : OwnedProgram) (b : Budget) (limits : Limits) : TmuxIO Result := do
  let exit ← await p b
  return ⟨exit, ← gather p { b with untilMs := max b.untilMs ((← IO.monoMsNow) + 2000) } limits⟩

/-- Remove the created pane while it is the handle's. tmux checks that and removes the pane in
one step, so no respawn can come between, and prints which of the two it was. A pane that holds
another program stays. That, like a pane that is already gone, leaves nothing to remove and is
no error. A start that failed cannot tell another program from its own, so a pane it leaves is
an error. Any failure leaves the handle open for another attempt. A daemon that cannot be
reached raises {name}`Error.absent`: it may still hold the pane, as one that only recreated its
socket does. -/
def remove (p : OwnedProgram) (b : Budget) : TmuxIO Unit := do
  gate p.parent
  if ← p.released.get then return
  owned p.parent p.pane
  let id := p.pane.id.render
  let started := p.birth != 0
  let mine := if started then ownership else leftover p.holder
  let mark ← freshMark
  let kill := #["if-shell", "-F", "-t", id, mine,
    s!"kill-pane -t {id} ; display-message -p '{mark}removed'",
    s!"display-message -p -t {id} '{mark}{mine}'"]
  match ← (send p.parent b #[kill] true id mark).toBaseIO with
  | .ok reply =>
    let answer := afterMark mark reply
    unless answer == some "removed\n".toUTF8 do
      unless answer == some "0\n".toUTF8 do
        throw (.protocol s!"tmux did not say whether {id} still holds the program")
      unless started do
        throw (.protocol s!"{id} stays, because it may hold another client's program")
    p.released.set true
  | .error (.stale gone) => if gone == id then p.released.set true else throw (.stale gone)
  | .error e => throw e

/-- Run a step that cleans up on a task that the caller's cancellation does not reach. Other
calls on the connection can hold it up for 30 seconds, and each of its requests then has 1.5
seconds. -/
def apart (step : Budget → TmuxIO α) : BaseIO (Except Error α) := do
  let b := { ← budget { timeout := 30000 } with held := some 1500 }
  IO.wait (← BaseIO.asTask (step b).toBaseIO .dedicated)

/-- Whether a request ended before its client started, so the daemon never saw it. -/
def unsent : Error → Bool
  | .closed | .deadline { stage := .prepare, .. } | .cancelled { stage := .prepare, .. } => true
  | _ => false

/-- Remove the pane by {name}`apart`. The removal is sent twice when the first try ends without
an answer. That tells a pane that is gone from one that stays when a user's hook held up the
reply, or when tmux gave up on the check. -/
def release (p : OwnedProgram) : BaseIO (Option Error) := do
  let result ← apart fun b => do
    match ← (remove p b).toBaseIO with
    | .ok () => return ()
    | .error e => if e matches .absent || unsent e then throw e else remove p b
  return match result with
    | .ok () => none
    | .error e => some e

/-- Whether an error is what a request on a lost connection raises, when it does not pass
through {name}`reach`. -/
def symptom : Error → Bool
  | .absent | .closed | .identity _ | .stale "server generation" => true
  | .command f | .uncertain f _ => serverExited f
  | _ => false

/-- Remove the pane after {lit}`body` and report both outcomes. When the daemon cannot be
reached, {name}`Error.absent` takes the place of the body's error, unless {lit}`keep` holds of
that error. {name}`Error.absent` from another connection does not count, because the removal
succeeds then. -/
def finish (p : OwnedProgram) (body : Except Error α) (keep : Error → Bool := fun _ => false) :
    BaseIO (Report α) := do
  let cleanup ← release p
  let body := match body, cleanup with
    | .error e, some .absent => .error (if keep e then e else .absent)
    | _, _ => body
  return ⟨body, p, cleanup⟩

/-- Read the process ID from the line that reports a start: {name}`ownership` and then the value
of {name}`startOption`. A record that tmux cut off gives none, because {name}`ownership` prints
no {lit}`1` for it. 0 and 1 are refused, because {lit}`kill` takes them for a process group and
for init. -/
def recordedPid (line : ByteArray) : Option Nat := do
  guard (Protocol.stripPrefixAt "1".toUTF8 line 0)
  let mut stop := 1
  while stop < line.size && line[stop]! != 32 do stop := stop + 1
  (decimal? (← String.fromUTF8? (line.extract 1 stop))).filter (· > 1)

/-- A word that is no tmux command. tmux refuses it by name and drops the rest of the queue. -/
def replaced : String := "libtmux-program-replaced"

/-- Create the pane with a placeholder, arm retention and only then start the program,
so a program that exits at once still leaves its status. The queue that starts the
program also records it in {name}`startOption`, before tmux can notice an exit or run a
later respawn, and prints the record. Everything is checked before the first command, and a
failure after it removes the new pane or names it in the error.

Somebody can put a program of their own into the new pane first. So the queue that replaces the
placeholder goes on only while the pane holds it. tmux checks that and starts the program in one
step.

When the caller ends the first request early, the pane is the one tmux had printed by then. It
prints that before it runs a hook. Without it the pane is the only one with the start command of
this placeholder. If nothing tells which it is, the placeholder ends two seconds after the
request's deadline. -/
def launch (c : Connection) (b : Budget) (session : SessionRef) (argv : Array String)
    (opts : Options) : TmuxIO OwnedProgram := do
  let v := c.daemon.version
  gate c
  TmuxIO.ofExcept (v.require .programArgv)
  owned c session
  let path := (opts.env.findRev? (·.1 == "PATH")).map (·.2)
  let program ← TmuxIO.ofExcept (direct argv path)
  let respawn := fun (target : String) => Command.respawnWords "respawn-pane" target {
    directory := opts.directory, env := opts.env, command := program }
  -- The placeholder outlives this request by two seconds, so the queue that replaces
  -- it is sent while it runs.
  let left := (b.untilMs - (← IO.monoMsNow) + 999) / 1000 + 2
  let stand := placeholder (← IO.rand 0 0x7FFFFFFFFFFFFFFF) (min left 2147483647)
  let holder := " ".intercalate stand.toList
  let retain := OptionKey.remainOnExit
  let mark ← freshMark
  -- Print the record and then, from the daemon's side, where its process comes from.
  let report := fun (target mark : String) => #[
    #["display-message", "-p", "-t", target, mark ++ ownership ++ "#{" ++ startOption ++ "}"],
    #["if-shell", "-t", target, reportOrigin c target, ""],
    #["display-message", "-p", "-t", target, mark ++ "from #{" ++ originOption ++ "}"]]
  let arm := fun (pane : PaneId) => do
    let target := pane.render
    let guard := #["if-shell", "-F", "-t", target, holding holder, "", replaced]
    return #[
      guard,
      #["set-option", "-p", "-t", target, "--", retain.token, retain.encode .on],
      -- An empty format keeps tmux's own "Pane is dead" line out of the output.
      #["set-option", "-p", "-t", target, "--", "remain-on-exit-format", ""],
      -- A hook of the user's can have held up the two commands above.
      guard,
      ← respawn target,
      #["set-option", "-p", "-F", "-t", target, "--", startOption, startRecord]] ++
      report target mark
  let hold ← TmuxIO.ofExcept (do Command.newWindow session.id {
    name := opts.name, command := ← Program.checked stand[0]! (stand.extract 1 stand.size) })
  for item in #[hold.words] ++ (← TmuxIO.ofExcept (arm ⟨0⟩)) do
    let _ ← TmuxIO.ofExcept (Native.prepare v item)
  TmuxIO.ofExcept (fields.validate v)
  -- The first such word is the FORMAT of `-F`. A caller's window name comes after it.
  let ids := "#{window_id}:#{pane_id}"
  let named := match hold.words.idxOf? ids with
    | some i => hold.words.modify i (mark ++ ·)
    | none => hold.words
  let created := fun (line : ByteArray) => do
    let made := bindWindow c (← TmuxIO.ofExcept (hold.decode line))
    return (⟨made.pane, made.window, c, holder, 0, none, ← IO.mkRef false⟩ : OwnedProgram)
  let early ← IO.mkRef ByteArray.empty
  let reply ← (do
    let bytes ← send c b #[named] true session.id.render mark (partly := early)
    let some line := afterMark mark bytes
      | throw (uncertain c "new-window" (some session.id.render) "no window ID in the reply")
    created line : TmuxIO OwnedProgram).toBaseIO
  let p ← match reply with
    | .ok p => pure p
    | .error e =>
      if unsent e then throw e
      let undo := fun (line : ByteArray) => do
        TmuxIO.ofExcept (← finish (← created line) (.error e)).result
      if let some line := afterMark mark (← early.get) then return ← undo line
      let mine := #["list-panes", "-a", "-f", holding holder, "-F", mark ++ ids]
      match ← apart fun b => send c b #[mine] false "server" mark with
      | .ok bytes =>
        -- tmux lists a window once for each session that shows it.
        match (marked mark bytes).toList.eraseDups with
        | [] => throw e
        | [line] => return ← undo line
        | lines => throw (.cleanup (some e)
            #[s!"{lines.length} panes run the placeholder of the start, so all of them stay"])
      | .error .absent => throw .absent
      | .error issue => throw (.cleanup (some e) #[s!"look for the pane of the start: {issue}"])
  let id := p.pane.id.render
  let birthOf := fun (mark : String) (bytes : ByteArray) =>
    (afterMark mark bytes).bind recordedPid
  let originOf := fun (mark : String) (birth : Nat) (bytes : ByteArray) =>
    afterMark (mark ++ s!"from {birth} ") bytes
  let begin : TmuxIO ByteArray := do
    match ← (send c b (← TmuxIO.ofExcept (arm p.pane.id)) true id mark).toBaseIO with
    | .error (.command f) =>
      let text := (String.fromUTF8? f.stderr).getD ""
      throw (if text.contains replaced then .stale id else .command f)
    | answer => TmuxIO.ofExcept answer
  let armed ← (do
    let bytes ← match ← begin.toBaseIO with
      -- tmux can give up on the comparison too. A refused queue has started nothing.
      | .error (.stale _) => begin
      | answer => TmuxIO.ofExcept answer
    if let some birth := birthOf mark bytes then
      if let some origin := originOf mark birth bytes then
        return { p with birth, started := startOfOrigin c.daemon.pid origin }
    -- tmux gave up on the record or on a part of the report. Complete the record while the pane
    -- still holds the process whose ID is in it, and read both once more.
    let again ← freshMark
    let complete := #["if-shell", "-F", "-t", id, digit same,
      s!"set-option -p -F -t {id} -- {startOption} '{startRecord}'"]
    let bytes ← send c b (#[complete] ++ report id again) true id again
    let some birth := birthOf again bytes
      | do
        -- The program can have removed its own pane. tmux prints an empty report then, and only
        -- has-session fails for a pane that is gone. It prints nothing itself.
        let asked := #[#["has-session", "-t", id], #["display-message", "-p", again]]
        let _ ← send c b asked false id again
        throw (.protocol s!"tmux did not report the program it started in {id}")
    let started := (originOf again birth bytes).bind (startOfOrigin c.daemon.pid)
    return { p with birth, started } : TmuxIO OwnedProgram).toBaseIO
  match armed with
  | .ok p => return p
  | .error e => TmuxIO.ofExcept (← finish p (.error e)).result

end Tmux.OwnedProgram

public section
namespace Tmux
namespace OwnedProgram
open Internal

/-- Read whether the program has ended. {name}`Option.none` means it is still running. A child
the program leaves behind does not hide the exit. When tmux keeps the pane's terminal open for
one, this gives tmux up to half a second to read the last output before it returns. A pane that
was respawned raises {name}`Error.stale`. -/
def poll (p : OwnedProgram) (request : RequestOptions := {}) : TmuxIO (Option Exit) := do
  observe p (← budget request)

/-- Wait until the program has ended and return its exit status or signal. A program
that ended before the first reading is reported the same way. When the request's timeout
passes first this raises {name}`Error.deadline` and the program keeps running, so the
caller can wait again, {lit}`terminate` it or {lit}`close` the handle. A pane that was
respawned raises {name}`Error.stale`.

A {lit}`pipe-pane` command that a user set on the pane can still have output to read when the
program ends. Removing the pane would throw that output away, so this waits for the command until
the request's deadline. It then returns the exit. -/
def wait (p : OwnedProgram) (request : RequestOptions := {}) : TmuxIO Exit := do
  await p (← budget request)

/-- Read what the program has printed so far, at most {lit}`limits.lines` rows of
history above the screen and {lit}`limits.bytes` bytes. This reads the terminal's grid
as plain text: escape sequences have taken effect, colors are left out and blank rows at
the end are dropped.

tmux closes the terminal when it collects the program, so the end of the output can be
missing when the program exits right after writing. This still happens on tmux 3.8. The
exit status and signal are exact either way. A pane that was respawned raises
{name}`Error.stale`. While an {lit}`after-capture-pane` or {lit}`after-display-message` hook is
set, its output cannot be told from the program's and this raises {name}`Error.protocol`. -/
def collect (p : OwnedProgram) (limits : Limits := {}) (request : RequestOptions := {}) :
    TmuxIO Output := do
  gather p (← budget request) limits

/-- Ask the program to stop with {lit}`SIGTERM`, or {lit}`SIGKILL` when {lit}`force` is
set, then return without waiting. Call {name}`OwnedProgram.wait` to read the signal back.
A program that has already ended is left alone, and a pane that was respawned raises
{name}`Error.stale`.

A shell that the daemon starts sends the signal, so it reaches the program also when this
process cannot see it, as from outside the daemon's container. The shell first requires that the
process with the recorded ID is a child of the daemon and has the start time recorded when
the program started. When the system does not show that, this raises {name}`Error.protocol` and
no signal is sent. The check and the signal are two steps, so a process that gets the ID of a
program ending between them would get the signal. Without {lit}`/proc`, as on macOS, start times
are compared to the second.

Children the program leaves behind get no signal. -/
def terminate (p : OwnedProgram) (force := false) (request : RequestOptions := {}) :
    TmuxIO Unit := sticky p do
  let b ← budget request
  let c ← live p
  let ended := fun (reading : Reading) => do
    return reading.dead || (← TmuxIO.ofExcept reading.exit).isSome
  if ← ended (← read c b p.pane) then return
  -- tmux 3.8 prints no process ID for a program that closed its terminal, so the process itself
  -- has to show that it is the program.
  let id := p.pane.id.render
  let mark ← freshMark
  let says := mark ++ "says "
  let say := fun (word : String) => s!"display-message -p '{says}{word}'"
  let test := fun (script : String) => s!"if-shell '{Internal.literalFormat script}'"
  let ask := fun started => do
    let found := s!"p={p.birth}; {originScript}[ \"$o\" = \"{c.daemon.pid} {started}\" ]"
    let signal := s!"{found} && kill -s {if force then "KILL" else "TERM"} $p"
    -- `if-shell` takes the answer from the exit status. It prints nothing for a client that
    -- has gone, which ends tmux before 3.8 when `run-shell` does it.
    let bytes ← send c b #[#["if-shell", "-F", "-t", id, ownership,
      test signal ++ " { " ++ say "sent" ++ " } { " ++
        test found ++ " { " ++ say "kept" ++ " } { " ++ say "other" ++ " } }",
      say "unsure"]] true id says
    let some line := afterMark says bytes
      | throw (uncertain c "if-shell" (some id) "the daemon did not say whether it sent a signal")
    return line
  let mut answer := none
  for _ in [0:2] do
    answer ← p.started.mapM ask
    if answer == some "sent\n".toUTF8 then return
    -- The program can end or be replaced between the reading and the signal.
    if ← ended (← read c b p.pane) then return
    -- It did neither, so tmux gave up on comparing the record.
    unless answer == some "unsure\n".toUTF8 do break
  if answer == some "kept\n".toUTF8 then
    throw (.command (evidence c (some id) {
      command := "kill", stage := .response, exitCode := some 1,
      stderr := s!"the system refused the signal for process {p.birth}\n".toUTF8 }))
  throw (.protocol
    s!"process {p.birth} could not be identified as the program, so no signal was sent")

/-- Remove the program's pane and no other. The window created for it goes with it, unless
another client put a pane of its own there. The session and everything else on the server
stay.

A pane that somebody respawned holds their program, so this succeeds and leaves it as it is.
It keeps {lit}`remain-on-exit` from the start of this program. A pane that is already gone is
no error either.

A program that is still running loses its terminal and gets the hang-up signal, which ends it
unless it ignores that signal. Such a program outlives this call, as it outlives a respawn.
{name}`OwnedProgram.terminate` can end it before either. Output that a user's {lit}`pipe-pane`
command has not read yet is lost with the pane. {name}`OwnedProgram.wait` gives it time first.

A second call does nothing, and other operations on a closed handle raise
{name}`Error.stale`. When the daemon is out of reach this raises {name}`Error.absent`, and
once the connection has ended it raises {name}`Error.closed`. Neither says that the pane is
gone: a borrowed server, or a daemon that lost its socket, may still hold it. After an error
the handle stays open, so the call can be repeated. -/
def close (p : OwnedProgram) (request : RequestOptions := {}) : TmuxIO Unit := do
  remove p (← budget request)

end OwnedProgram

namespace Connection
open Internal OwnedProgram

/-- Start {lit}`argv` in a new detached window of {lit}`session` and return a handle
that owns the new pane. The program receives the arguments exactly as given: no shell
splits or expands them, and a word ending in {lit}`;` stays one word. A name without a slash
is searched in the {lit}`PATH` of this process, or in the one {lit}`opts.env` gives. tmux does
not use the session's. A one-word program runs through {lit}`/usr/bin/env`, which replaces itself
with the program, and may not start with {lit}`-`. The same holds for every program with a
{lit}`PATH` in {lit}`opts.env`.

Retention is set on the pane before the program starts, so one that exits at once is
still observed. Call {name}`OwnedProgram.close` when done, or use
{lit}`Connection.withProgram` to have that happen on every path. A start that fails or is
cancelled removes its pane. {name}`Error.cleanup` says when it could not, and names a pane that
may hold another client's program by now. Another client can put one there before {lit}`argv`
runs, and the start then fails and leaves it. A daemon that is out of reach raises
{name}`Error.absent`. Requires tmux 3.7 or newer. An older daemon raises
{name}`Error.unsupported` and gets no pane.

versionadded: 0.3.0 -/
def startProgram (c : Connection) (session : SessionRef) (argv : Array String)
    (opts : Options := {}) (request : RequestOptions := {}) : TmuxIO OwnedProgram := do
  launch c (← budget request) session argv opts

/-- Do what {lit}`Connection.withProgram` does and report the body's outcome and the removal
apart. This keeps the body's value when the pane could not be removed, and the handle to try
again with. Only a start that fails raises an error.

versionadded: 0.3.0 -/
def withProgramReport (c : Connection) (session : SessionRef) (argv : Array String)
    (body : OwnedProgram → TmuxIO α) (opts : Options := {})
    (request : RequestOptions := {}) : TmuxIO (Report α) := do
  let p ← launch c (← budget request) session argv opts
  finish p (← (body p).toBaseIO) (keep := (!symptom ·))

/-- Start a program as {name}`Connection.startProgram` does, run {lit}`body` and remove
the pane afterwards whether {lit}`body` returned, failed or was cancelled. Removal waits up to
30 seconds for other calls on the connection and then has a short deadline of its own. If it
fails, the result is {name}`Error.cleanup` carrying the body's error when there was one.
{name}`Connection.withProgramReport` keeps the body's value too. As with
{name}`OwnedProgram.close`, a pane that somebody respawned stays and the result is the body's,
and a program that ignores the hang-up signal outlives the scope.

When the daemon is out of reach the result is {name}`Error.absent` itself, also when
{lit}`body` returned a value. There is one exception. A {lit}`body` that failed for a reason
other than the lost daemon gives {name}`Error.cleanup` carrying its error.

versionadded: 0.3.0 -/
def withProgram (c : Connection) (session : SessionRef) (argv : Array String)
    (body : OwnedProgram → TmuxIO α) (opts : Options := {})
    (request : RequestOptions := {}) : TmuxIO α := do
  TmuxIO.ofExcept (← c.withProgramReport session argv body opts request).result

/-- Do what {lit}`Connection.runProgram` does and report the program's result and the removal
apart. This keeps the exit and the output when the pane could not be removed, and the handle to
try again with. Only a start that fails raises an error.

versionadded: 0.3.0 -/
def runProgramReport (c : Connection) (session : SessionRef) (argv : Array String)
    (opts : Options := {}) (limits : Limits := {}) (request : RequestOptions := {}) :
    TmuxIO (Report Result) := do
  let b ← budget request
  let p ← launch c b session argv opts
  finish p (← (outcome p b limits).toBaseIO)

/-- Start a program, wait for it to end, read its output and remove its pane in one
call. The request's timeout covers the run until the program has ended. If it passes first, the
pane is removed, which hangs up the program, and the call raises {name}`Error.deadline`. Reading
the output then has at least two seconds, and removal has the time {name}`Connection.withProgram`
gives it. If it fails, the call raises {name}`Error.cleanup`, whose text names the program's exit.
{name}`Connection.runProgramReport` returns the whole result. The output has the limit
{name}`OwnedProgram.collect` describes for a program that exits right after writing. A daemon that
goes out of reach during the run raises {name}`Error.absent`. A pane that is respawned during it
stays and raises {name}`Error.stale`.

versionadded: 0.3.0 -/
def runProgram (c : Connection) (session : SessionRef) (argv : Array String)
    (opts : Options := {}) (limits : Limits := {}) (request : RequestOptions := {}) :
    TmuxIO Result := do
  let report ← c.runProgramReport session argv opts limits request
  match report.body, report.result with
  | .ok run, .error (.cleanup none issues) =>
    throw (.cleanup none (issues.push s!"the program ended with {run.exit}"))
  | _, result => TmuxIO.ofExcept result

end Connection
end Tmux
