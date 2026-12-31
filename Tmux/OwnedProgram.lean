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

A respawn of the pane ends the program and puts another in its place. From then on every
call but {lit}`close` raises {lit}`Error.stale`, also when the replacement has ended. One
case goes unnoticed. On tmux 3.8, a respawn that a tmux hook such as {lit}`pane-died` runs,
with the same command or with none, cannot be told apart once the replacement has closed
the pane's terminal or ended.

versionadded: 0.3.0 -/
structure OwnedProgram where
  /-- Only a start that armed retention before the program ran can issue a handle. -/
  private mk ::
  /-- The pane created for the program. Use it to send input or read the screen. -/
  pane : PaneRef
  /-- The window created to hold the pane. It disappears with the pane. -/
  window : WindowRef
  /-- The connection that created the pane and checks every later request. -/
  private parent : Connection
  /-- The process ID tmux reported for the program in the command queue that started it.
  {lit}`OwnedProgram.terminate` signals no other. -/
  private birth : Nat
  /-- When that process started, as the system reports it. A process ID is reused and a
  start time is not. {name}`Option.none` when no process with that ID was a child of the
  daemon, as when this process cannot see the daemon's processes. -/
  private started : Option String
  /-- Set once the pane is known to be gone, so a second close sends nothing. -/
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
  /-- Variables added to the program's environment. -/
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
  /-- Whether {name}`Limits` left out earlier rows or bytes that tmux still held. -/
  truncated : Bool

/-- Decode the rows as UTF-8. Invalid text raises {name}`Error.decode`. -/
def Output.text (output : Output) : Except Error String :=
  Internal.text "capture-pane" output.bytes

/-- What {lit}`Connection.runProgram` returns after the pane is gone.

versionadded: 0.3.0 -/
structure Result where
  /-- How the program ended. -/
  exit : Exit
  /-- What it printed, within the requested limits. -/
  output : Output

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
line. A one-word program runs through a fixed {lit}`sh` script that replaces itself with
its first argument. The program name is an argument there, never shell source. -/
def direct (argv : Array String) : Except Error Program := do
  let some executable := argv[0]? | throw (.invalid "empty program argument vector")
  if executable.isEmpty then throw (.invalid "empty program name")
  if argv.any (·.contains '\x00') then throw (.invalid "NUL in a program argument")
  if argv.size == 1 then
    -- dash has no `exec --` and bash reads a leading dash as an option of `exec`.
    if executable.startsWith "-" then
      throw (.invalid "a one-word program name cannot start with '-'")
    Program.checked "/bin/sh" #["-c", "exec \"$@\"", "sh", executable]
  else Program.checked executable (argv.extract 1 argv.size)

/-- A filter for {lit}`list-panes -a -f` that keeps the panes still running a
placeholder. -/
def placeholders : String := "#{m:*libtmux-program*,#{pane_start_command}}"

/-- Holds the new pane open until retention is armed. The respawn replaces it at once.
A start that loses tmux's reply has no handle to close the window with, so the
placeholder ends by itself after {lit}`seconds` and {lit}`sh` runs it under a name that
{name}`placeholders` finds. -/
def placeholder (seconds : Nat) : Program :=
  .program "/bin/sh" #["-c", "exec sleep \"$1\"", "libtmux-program", toString seconds]
    (by simp)

/-- Pane option that holds the command the program was started with, in tmux's own
spelling. {lit}`ownership` compares it with the pane's current one. -/
def startOption : String := "@libtmux-program-start"

/-- A FORMAT that is {lit}`1` while the pane holds the program the handle started. tmux keeps
the pane's ID when somebody respawns the pane, so the ID proves nothing. A respawn gives the
pane another process ID, but tmux 3.8 prints none once the pane's terminal is closed. It
leaves the pane with the command it was given and, from tmux 3.8, fires
{lit}`pane-created`, where the start left a hook that removes {name}`startOption`. -/
def ownership (birth : Option Nat) : String :=
  let command := "#{==:#{pane_start_command},#{" ++ startOption ++ "}}"
  match birth with
  | none => command
  | some pid =>
    "#{&&:" ++ command ++ ",#{?pane_pid,#{==:#{pane_pid}," ++ toString pid ++ "},1}}"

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
  /-- {lit}`pane_pid`. tmux 3.8 prints nothing here once the pane's terminal is closed, by
  a program that ended or by one that still runs. -/
  pid : String
  /-- Rows of history above the visible screen. -/
  history : Nat

/-- The fields of one {name}`Reading` after the first, each framed by its byte count. -/
def fields : Format.Schema .panes (PaneId × (Bool → Reading)) :=
  (fun id dead status signal pid history =>
    (id, fun own => ⟨own, dead, status, signal, pid, history⟩)) <$>
    Format.paneId <*> Format.paneDead <*>
    Format.stringField (.ofString "pane_dead_status") <*>
    Format.stringField (.ofString "pane_dead_signal") <*>
    Format.stringField (.ofString "pane_pid") <*>
    Format.natField (.ofString "history_size")

/-- The command that lists the pane's own row, which starts with {lit}`mark` and the digit
of {name}`ownership`. Its window never holds another pane unless the caller adds one, and
the filter drops those. -/
def row (pane : PaneId) (birth : Option Nat) (mark : String) : Array String :=
  let id := pane.render
  #["list-panes", "-t", id, "-f", "#{==:#{pane_id}," ++ id ++ "}",
    "-F", mark ++ ownership birth ++ fields.render]

/-- Text no other line of a reply contains. A hook that prints to the client adds lines
before and after the row, so {lit}`Reading.ofRow` looks for the mark. -/
def freshMark : BaseIO String := return s!"libtmux-{← IO.rand 0 0x7FFFFFFFFFFFFFFF}-"

/-- The bytes that follow {lit}`mark` on its line, with the line feed. -/
def afterMark (mark : String) (bytes : ByteArray) : Option ByteArray := Id.run do
  let mark := mark.toUTF8
  for start in [0:bytes.size] do
    if Protocol.stripPrefixAt mark bytes start then
      let mut stop := start + mark.size
      while stop < bytes.size && bytes[stop]! != 10 do stop := stop + 1
      return some (bytes.extract (start + mark.size) (stop + 1))
  return none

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

/-- Read the pane's own row. A missing pane raises {name}`Error.stale`, and so does a pane
that holds another program than the one {lit}`birth` names. -/
def read (c : Connection) (b : Budget) (pane : PaneRef) (birth : Nat) : TmuxIO Reading := do
  TmuxIO.ofExcept (fields.validate c.daemon.version)
  let mark ← freshMark
  let bytes ← execute c b #[row pane.id (some birth) mark] false (some pane.id.render)
  let reading ← TmuxIO.ofExcept (Reading.ofRow pane.id mark bytes b.stdoutLimit)
  unless reading.own do throw (.stale pane.id.render)
  return reading

/-- The program has ended once tmux has both closed the terminal and collected the
program. Either can come first, and output can still arrive between them. -/
def Reading.exit (reading : Reading) : Except Error (Option Exit) := do
  let found ← Exit.ofFields reading.status reading.signal
  return if reading.dead then found else none

/-- Print history and screen with a witness on both sides. Unlike
{name}`Internal.capture` this accepts a dead pane, which is where the output of a
finished program is. The witness carries {name}`ownership`, because a respawn can come
between the last reading and this one. -/
def screen (c : Connection) (b : Budget) (pane : PaneRef) (birth lines : Nat) :
    TmuxIO ByteArray := do
  let id := pane.id.render
  let names := #["after-capture-pane", "after-display-message"]
  let witness := #["display-message", "-p", "-t", id,
    "pane=#{pane_id}/" ++ ownership (some birth)]
  let rows := captureArgs id { joinWrapped := true, history := lines }
  let bytes ← execute c b (hookChecks names id ++ #[witness, rows, witness]) false (some id)
  let mark := "pane=" ++ id ++ "/1\n"
  let body ← TmuxIO.ofExcept (afterHooks bytes names)
  let other := ("pane=" ++ id ++ "/0\n").toUTF8
  if body.extract 0 other.size == other then throw (.stale id)
  let grid ← TmuxIO.ofExcept (afterHeader body mark)
  let stop := grid.size - mark.utf8ByteSize
  unless grid.extract stop grid.size == mark.toUTF8 do
    throw (.protocol "lost capture witness")
  return grid.extract 0 stop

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

/-- Read the parent's process ID and the start time in ticks from {lit}`/proc/PID/stat`.
The program chooses the name in parentheses, so the fields are counted after the last
closing one. -/
def originOfStat (stat : ByteArray) : Option (Nat × String) := do
  let mut start := stat.size
  while start > 0 && stat[start - 1]! != 41 do start := start - 1
  guard (start > 0)
  let words := (← String.fromUTF8? (stat.extract start stat.size)).trimAscii.toString.splitOn " "
  -- `words` starts at the third field. The parent is the fourth and the start the 22nd.
  let started ← words[19]?
  let _ ← decimal? started 18446744073709551615
  return (← decimal? (← words[1]?), started)

/-- Read the parent's process ID and the start time, which has a resolution of one second,
from {lit}`ps -o ppid= -o lstart=`. -/
def originOfPs (line : ByteArray) : Option (Nat × String) := do
  match ((← String.fromUTF8? line).trimAscii.toString.splitOn " ").filter (!·.isEmpty) with
  | parent :: date => guard (!date.isEmpty); return (← decimal? parent, " ".intercalate date)
  | [] => none

/-- The parent and the start time of a process, or {name}`Option.none` when the system shows
no such process. Linux answers from {lit}`/proc`, other systems through {lit}`ps`. -/
def origin (pid : Nat) (b : Budget) : TmuxIO (Option (Nat × String)) := do
  if ← System.FilePath.pathExists "/proc/self/stat" then
    return (← (IO.FS.readBinFile s!"/proc/{pid}/stat").toBaseIO).toOption.bind originOfStat
  match ← (run "ps" #["-o", "ppid=", "-o", "lstart=", "-p", toString pid] "ps" b).toBaseIO with
  | .ok found => return if found.status == 0 then originOfPs found.stdout else none
  | .error (.launch ..) => return none
  | .error e => throw e

/-- Refuse a daemon older than the first release of {lit}`program-owned`. Every entry
point of the program run starts here, before it sends a command. -/
def gate (c : Connection) : TmuxIO Unit :=
  TmuxIO.ofExcept (c.daemon.version.require .programOwned)

/-- Refuse an older daemon, a released handle, a closed scope and a handle from another
connection. -/
def live (p : OwnedProgram) : TmuxIO Connection := do
  gate p.parent
  if ← p.released.get then throw (.stale p.pane.id.render)
  checkRef p.parent p.pane
  return p.parent

/-- One exit reading under a budget shared with the caller's other steps. -/
def observe (p : OwnedProgram) (b : Budget) : TmuxIO (Option Exit) := do
  let c ← live p
  TmuxIO.ofExcept (← read c b p.pane p.birth).exit

/-- Poll until the program has ended. The first reading is immediate. Later ones back
off to ten a second, each costing one tmux client. -/
def await (p : OwnedProgram) (b : Budget) : TmuxIO Exit := do
  let mut delay := 10
  repeat
    b.check "wait for exit"
    if let some exit ← observe p b then return exit
    pause b.untilMs delay b.cancel
    delay := min (delay * 2) 100
  throw (.protocol "wait ended without a result")

/-- Read the output under a budget shared with the caller's other steps. -/
def gather (p : OwnedProgram) (b : Budget) (limits : Limits) : TmuxIO Output := do
  let c ← live p
  let reading ← read c b p.pane p.birth
  return bound (← screen c b p.pane p.birth limits.lines) limits (reading.history > limits.lines)

/-- Remove the created pane, which takes its window with it. A pane that is already gone
counts as removed. Any other failure leaves the handle open for another attempt. A
server socket that is absent raises {name}`Error.absent`: nothing was sent, and a daemon
that only recreated its socket still holds the pane. -/
def remove (p : OwnedProgram) (b : Budget) : TmuxIO Unit := do
  gate p.parent
  if ← p.released.get then return
  checkRef p.parent p.pane
  let id := p.pane.id.render
  match ← (execute p.parent b #[(Command.killPane p.pane.id).words] true (some id)).toBaseIO with
  | .ok _ => p.released.set true
  | .error (.stale gone) => if gone == id then p.released.set true else throw (.stale gone)
  | .error e => throw e

/-- Remove the pane with its own short deadline, on a task that the caller's cancellation
does not reach. -/
def release (p : OwnedProgram) : BaseIO (Option Error) := do
  let task ← BaseIO.asTask (do
    let finish ← budget { timeout := 1500 }
    match ← (remove p finish).toBaseIO with
    | .ok () => return none
    | .error e => return some e) .dedicated
  IO.wait task

/-- A failed removal as text for {name}`Error.cleanup`. -/
def unremoved (p : OwnedProgram) (e : Error) : String := s!"remove {p.pane.id.render}: {e}"

/-- Remove the pane as {name}`release` does and report a failure as text. -/
def dispose (p : OwnedProgram) : BaseIO (Option String) :=
  return (← release p).map (unremoved p)

/-- Remove the pane after the body and report both outcomes. An absent server socket is
reported as {name}`Error.absent` itself and not as a failed cleanup, whether the body or
the removal found it: no removal could be sent. A request that finds the socket absent
also closes the connection, which tells that case from an {name}`Error.absent` another
connection raised in the body. -/
def finish (p : OwnedProgram) (result : Except Error α) : TmuxIO α := do
  if result matches .error .absent then
    if ← p.parent.closed.get then throw .absent
  match result, ← release p with
  | .ok value, none => return value
  | .error e, none => throw e
  | .ok _, some .absent => throw .absent
  | .ok _, some issue => throw (.cleanup none #[unremoved p issue])
  | .error e, some issue => throw (.cleanup (some e) #[unremoved p issue])

/-- Create the pane with a placeholder, arm retention and only then start the program,
so a program that exits at once still leaves its status. The queue that starts the
program also records its start command in {name}`startOption` and reads its process ID,
before tmux can notice an exit or run a later respawn. Everything is checked before the
first command, and a failure after it removes the new pane. A lost reply to the first
command leaves no pane ID to remove. That window keeps only the placeholder, which ends
two seconds after the request's deadline. -/
def launch (c : Connection) (b : Budget) (session : SessionRef) (argv : Array String)
    (opts : Options) : TmuxIO OwnedProgram := do
  let v := c.daemon.version
  gate c
  TmuxIO.ofExcept (v.require .programArgv)
  checkRef c session
  let program ← TmuxIO.ofExcept (direct argv)
  let respawn := fun (target : String) => Command.respawnWords "respawn-pane" target {
    directory := opts.directory, env := opts.env, command := program }
  let retain := OptionKey.remainOnExit
  let mark ← freshMark
  let arm := fun (pane : PaneId) => do
    let target := pane.render
    let mut items := #[
      #["set-option", "-p", "-t", target, "--", retain.token, retain.encode .on],
      -- An empty format keeps tmux's own "Pane is dead" line out of the output.
      #["set-option", "-p", "-t", target, "--", "remain-on-exit-format", ""],
      ← respawn target,
      #["set-option", "-p", "-F", "-t", target, "--", startOption, "#{pane_start_command}"]]
    -- After the respawn above, so that only a later one removes the option.
    if v.atLeast (.stable 8) then
      items := items.push #["set-hook", "-p", "-t", target, "--", "pane-created",
        s!"set-option -p -q -u -t {target} {startOption}"]
    return items.push (row pane none mark)
  -- The placeholder outlives this request by two seconds, so the queue that replaces
  -- it is sent while it runs.
  let left := (b.untilMs - (← IO.monoMsNow) + 999) / 1000 + 2
  let hold ← TmuxIO.ofExcept (Command.newWindow session.id {
    name := opts.name, command := placeholder (min left 2147483647) })
  for item in #[hold.words] ++ (← TmuxIO.ofExcept (arm ⟨0⟩)) do
    let _ ← TmuxIO.ofExcept (Native.prepare v item)
  TmuxIO.ofExcept (fields.validate v)
  let ids := "#{window_id}:#{pane_id}"
  let marked := hold.words.map fun word => if word == ids then mark ++ ids else word
  let reply ← execute c b #[marked] true (some session.id.render)
  let some line := afterMark mark reply
    | throw (uncertain c "new-window" (some session.id.render) "no window ID in the reply")
  let made := bindWindow c (← TmuxIO.ofExcept (hold.decode line))
  let p : OwnedProgram := ⟨made.pane, made.window, c, 0, none, ← IO.mkRef false⟩
  let id := made.pane.id.render
  let armed ← (do
    let bytes ← execute c b (← TmuxIO.ofExcept (arm made.pane.id)) true (some id)
    let reading ← TmuxIO.ofExcept (Reading.ofRow made.pane.id mark bytes b.stdoutLimit)
    -- Never record 0 or 1, which name this process group and init to `kill`.
    let some birth := (decimal? reading.pid).filter (· > 1)
      | throw (.protocol "tmux reported no process ID for the started program")
    -- A process with another parent is not the program: it has ended, or its process ID
    -- belongs to a PID namespace this process does not share.
    let found := (← origin birth b).filter (·.1 == c.daemon.pid)
    return { p with birth, started := found.map (·.2) } : TmuxIO OwnedProgram).toBaseIO
  match armed with
  | .ok p => return p
  | .error e =>
    if let some issue ← dispose p then throw (.cleanup (some e) #[issue])
    throw e

end Tmux.OwnedProgram

public section
namespace Tmux
namespace OwnedProgram
open Internal

/-- Read once whether the program has ended. {name}`Option.none` means it is still
running or tmux is still reading its last output. A program whose child keeps the pane's
terminal open has not ended until that child closes it. A pane that was respawned raises
{name}`Error.stale`. -/
def poll (p : OwnedProgram) (request : RequestOptions := {}) : TmuxIO (Option Exit) := do
  observe p (← budget request)

/-- Wait until the program has ended and return its exit status or signal. A program
that ended before the first reading is reported the same way. When the request's timeout
passes first this raises {name}`Error.deadline` and the program keeps running, so the
caller can wait again, {lit}`terminate` it or {lit}`close` the handle. A pane that was
respawned raises {name}`Error.stale`. -/
def wait (p : OwnedProgram) (request : RequestOptions := {}) : TmuxIO Exit := do
  await p (← budget request)

/-- Read what the program has printed so far, at most {lit}`limits.lines` rows of
history above the screen and {lit}`limits.bytes` bytes. This reads the terminal's grid
as plain text: escape sequences have taken effect, colors are left out and blank rows at
the end are dropped.

tmux closes the terminal when it collects the program, so the end of the output can be
missing when the program exits right after writing. This still happens on tmux 3.8. The
exit status and signal are exact either way. A pane that was respawned raises
{name}`Error.stale`. -/
def collect (p : OwnedProgram) (limits : Limits := {}) (request : RequestOptions := {}) :
    TmuxIO Output := do
  gather p (← budget request) limits

/-- Ask the program to stop with {lit}`SIGTERM`, or {lit}`SIGKILL` when {lit}`force` is
set, then return without waiting. Call {name}`OwnedProgram.wait` to read the signal back.
A program that has already ended is left alone, and a pane that was respawned raises
{name}`Error.stale`.

The signal goes from this process to the process ID tmux reported when the program
started. The process with that ID must also have the start time recorded then. When the
system does not show that, this raises {name}`Error.protocol` and sends no signal. That is
the case when this process and the daemon do not share a PID namespace. The check and the
signal are two steps, so a process that gets the ID of a program ending between them would
get the signal. Without {lit}`/proc`, as on macOS, start times are compared to the second.

Children the program leaves behind keep the pane's terminal open, and the exit is not
reported until they end or the handle is closed. -/
def terminate (p : OwnedProgram) (force := false) (request : RequestOptions := {}) :
    TmuxIO Unit := do
  let b ← budget request
  let c ← live p
  let ended := fun (reading : Reading) => do
    return reading.dead || (← TmuxIO.ofExcept (Exit.ofFields reading.status reading.signal)).isSome
  if ← ended (← read c b p.pane p.birth) then return
  -- tmux 3.8 prints no process ID for a program that closed its terminal, and an ID can
  -- belong to another PID namespace. The process itself has to show that it is the program.
  let found := (← origin p.birth b).map (·.2)
  if p.started.isNone || found != p.started then
    if ← ended (← read c b p.pane p.birth) then return
    throw (.protocol
      s!"process {p.birth} could not be identified as the program, so no signal was sent")
  let sent ← run "kill" #[if force then "-KILL" else "-TERM", toString p.birth] "kill" b true
  if sent.status != 0 then
    -- The program can end between the reading and the signal.
    if ← ended (← read c b p.pane p.birth) then return
    throw (.command (evidence c (some p.pane.id.render) {
      command := "kill", stage := .response, exitCode := some sent.status,
      stderr := sent.stderr }))

/-- Remove the pane and the window created for it. A program that is still running loses
its terminal and gets the hang-up signal, which ends it unless it ignores that signal.
The pane is this handle's own, so a program somebody respawned in it goes with it.
The session and everything else on the server stay. A second call does nothing, and
other operations on a closed handle raise {name}`Error.stale`. When the server's socket
is absent this raises {name}`Error.absent`, and once the connection has ended it raises
{name}`Error.closed`. Neither says that the pane is gone: a borrowed server, or a daemon
that recreated its socket, may still hold it. -/
def close (p : OwnedProgram) (request : RequestOptions := {}) : TmuxIO Unit := do
  remove p (← budget request)

end OwnedProgram

namespace Connection
open Internal OwnedProgram

/-- Start {lit}`argv` in a new detached window of {lit}`session` and return a handle
that owns the new pane. The program receives the arguments exactly as given: no shell
splits or expands them, and a word ending in {lit}`;` stays one word. tmux searches the
session's {lit}`PATH` for a name without a slash. A one-word program runs through
{lit}`/bin/sh`, which replaces itself with the program, and may not start with {lit}`-`.

Retention is set on the pane before the program starts, so one that exits at once is
still observed. Call {name}`OwnedProgram.close` when done, or use
{lit}`Connection.withProgram` to have that happen on every path. Requires tmux 3.7 or
newer. An older daemon raises {name}`Error.unsupported` and gets no pane.

versionadded: 0.3.0 -/
def startProgram (c : Connection) (session : SessionRef) (argv : Array String)
    (opts : Options := {}) (request : RequestOptions := {}) : TmuxIO OwnedProgram := do
  launch c (← budget request) session argv opts

/-- Start a program as {name}`Connection.startProgram` does, run {lit}`body` and remove
the pane afterwards whether {lit}`body` returned, failed or was cancelled. Removal has
its own short deadline. If it fails, the result is {name}`Error.cleanup` carrying the
body's error when there was one. When the server's socket is absent no removal can be
sent, and the result is {name}`Error.absent` itself.

versionadded: 0.3.0 -/
def withProgram (c : Connection) (session : SessionRef) (argv : Array String)
    (body : OwnedProgram → TmuxIO α) (opts : Options := {})
    (request : RequestOptions := {}) : TmuxIO α := do
  let p ← launch c (← budget request) session argv opts
  finish p (← (body p).toBaseIO)

/-- Start a program, wait for it to end, read its output and remove its pane in one
call. The request's timeout covers the whole run. If it passes first, the pane is
removed, which hangs up the program, and the call raises {name}`Error.deadline`.
The output has the limit {name}`OwnedProgram.collect` describes for a program that
exits right after writing.

versionadded: 0.3.0 -/
def runProgram (c : Connection) (session : SessionRef) (argv : Array String)
    (opts : Options := {}) (limits : Limits := {}) (request : RequestOptions := {}) :
    TmuxIO Result := do
  let b ← budget request
  let p ← launch c b session argv opts
  finish p (← (do
    let exit ← await p b
    return (⟨exit, ← gather p b limits⟩ : Result)).toBaseIO)

end Connection
end Tmux
