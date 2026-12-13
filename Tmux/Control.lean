module

public import Tmux.Connection
public import Tmux.Control.Transport

/-! Optional, session-scoped tmux control mode. Ordinary snapshot and capture operations
keep their subprocess semantics. Use a fresh attachment to reconnect. No command is replayed. -/

public section
namespace Tmux

/-- One validated control client. Only a {name}`Connection` can issue this handle. -/
structure Control where
  /-- The scope first matches the attach reply, subscription and identity barrier. -/
  private mk ::
  /-- Client identity derived from the actual process PID and confirmed by the daemon. -/
  clientName : String
  /-- Session supplying pane output. Listings can still cover other sessions. -/
  session : SessionRef
  /-- Configuration fixed at attachment, including the delivery and layout modes. -/
  options : Control.Options
  /-- The parent connection retains ownership of the socket and generation check. -/
  private parent : Connection
  /-- A new channel and reply slot are allocated for each attachment. -/
  private channel : Internal.Channel.Shared

namespace Control
open Internal

/-- Reports an operation without including command arguments or pane contents in the label. -/
private def failure (c : Control) (verb : String) (effect := false)
    (target : Option String := none) : Failure :=
  let daemon := c.parent.daemon
  { command := verb, stage := .dispatch, uncertain := effect, target
    daemon := some (daemon.pid, daemon.started, toString daemon.version) }

/-- Checks the issuing scope even for an already attached client. -/
private def validate (c : Control) : TmuxIO Unit := do
  checkRef c.parent c.session
  TmuxIO.ofExcept (c.parent.daemon.version.require .control)

/-- Executes exactly one reviewed command. Multi-command syntax has no reply slot here. -/
private def exchange (c : Control) (b : Budget) (args : Array String) (effect := false)
    (target : Option String := none) (notice : Option String := none) : TmuxIO Block := do
  c.validate
  let checked ← if args[0]? == some "refresh-client" then pure args
    else TmuxIO.ofExcept (Native.prepare c.parent.daemon.version args true)
  let f := c.failure (checked[0]?.getD "control") effect target
  Channel.exchange c.channel b f checked notice

/-- Only accepts a single LF-terminated observation with no surrounding output. -/
private def scalar (block : Block) : TmuxIO String := do
  let some text := String.fromUTF8? block.body | throw (.protocol "non-text control reply")
  let [value, ""] := text.splitOn "\n" | throw (.protocol "expected a single control row")
  return value

/-- Confirms subscription processing with a subsequent identity check on the same client. -/
private def ready (c : Control) (b : Budget) : TmuxIO Unit := do
  let attach ← Channel.waitReply c.channel b (c.failure "attach-session")
  unless !attach.guard.fromClient && attach.body.isEmpty do
    throw (.protocol "invalid attachment receipt")
  let fields := "#{pane_id}/#{pane_width}/#{pane_height}/#{pane_active}/#{pane_dead}"
  let sub := "libtmux:%*:" ++ fields ++ "/#{q/a:pane_title}"
  let ack ← c.exchange b #["refresh-client", "-t", c.clientName, "-B", sub]
  unless ack.body.isEmpty do throw (.protocol "unexpected subscription reply")
  let fmt := "#{client_name} #{session_id} #{pid} #{start_time} #{version}"
  let barrier ← c.exchange b #["display-message", "-p", fmt]
  let d := c.parent.daemon
  let expected := s!"{c.clientName} {c.session.id} {d.pid} {d.started} {d.version}"
  unless (← scalar barrier) == expected do throw (.identity "control client, session or daemon")
  b.check "control readiness" .response

/-- One fresh process and one qualified server generation per attachment, including reconnects. -/
private def startClient (c : Connection) (session : SessionRef) (opts : Options) (b : Budget) :
    TmuxIO Channel.Running := do
  checkRef c session
  let v := c.daemon.version
  TmuxIO.ofExcept (v.require .control)
  if opts.newLayouts then TmuxIO.ofExcept (v.require .jsonLayout)
  if opts.maxRequests == 0 || opts.maxEvents == 0 || opts.eventBytes == 0 then
    throw (.invalid "control queue bounds must be positive")
  let mode := if opts.newLayouts then "ignore-size,new-layouts" else "ignore-size"
  withClient c b "attach-session" fun exe flags => do
    let args := flags ++ #["-C", "attach-session", "-t", session.id.render, "-f", mode]
    Channel.start exe args opts session.id

/-- Polls the queue under a caller deadline. Cancelling this wait leaves the attachment usable. -/
private def next (c : Control) (mode : Delivery) (options : RequestOptions) : TmuxIO Event := do
  let b ← budget options
  c.validate
  unless c.options.delivery == mode do throw (.invalid "wrong control delivery mode")
  repeat
    b.check "wait for control event"
    if let some item ← Channel.pop c.channel then return item
    IO.sleep 1
  throw (.protocol "event queue unavailable")

/-- Reads one ordered raw notification or generated block from an events attachment. -/
def nextEvent (c : Control) (options : RequestOptions := {}) : TmuxIO Event :=
  c.next .events options

/--
Returns a chunk of ordered process bytes for one pane on this session's bytes attachment.
A gap or overflowing queue ends delivery. A new attachment begins a new stream.
-/
def nextOutput (c : Control) (options : RequestOptions := {}) : TmuxIO Output := do
  let .output item ← c.next .bytes options | throw (.protocol "unexpected byte stream event")
  return item

/--
Acquires a fresh full snapshot initially, then after one or more changes observed by this
session's attachment. Several notifications can trigger a single read. Changes outside the
attached session need not trigger a read. The observation can span multiple instants.
-/
def nextSnapshot (c : Control) (options : RequestOptions := {}) : TmuxIO Snapshot := do
  let b ← budget options
  c.validate
  unless c.options.delivery == .snapshots do throw (.invalid "expected a snapshot attachment")
  repeat
    b.check "wait for control change"
    let dirty ← c.channel.state.atomically do
      let s ← get
      if s.closing then throw Error.closed
      if let some e := s.terminal then throw e
      set { s with dirty := false }
      return s.dirty
    if dirty then break
    IO.sleep 2
  try
    let remaining := b.untilMs - (← IO.monoMsNow)
    c.parent.snapshot { options with timeoutMs := remaining }
  catch e =>
    c.channel.state.atomically do modify fun s => { s with dirty := true }
    throw e

/-- Parses the complete line-safe ID grammar before associating a listing with its receipt. -/
private def listing (c : Control) (args : Array String) (parse : String → Option α)
    (options : RequestOptions) : TmuxIO (Receipt (Array α)) := do
  let b ← budget options
  let block ← c.exchange b args
  let some text := String.fromUTF8? block.body | throw (.protocol "invalid listing text")
  unless text.endsWith "\n" do throw (.protocol "expected a complete control listing")
  let mut rows := #[]
  for line in (text.dropEnd 1).toString.splitOn "\n" do
    let some row := parse line | throw (.protocol "invalid control listing row")
    rows := rows.push row
  b.check "control listing" .response
  return ⟨block.guard, rows⟩

/-- Lists session IDs in the daemon's native order. -/
def listSessions (c : Control) (options : RequestOptions := {}) :
    TmuxIO (Receipt (Array SessionId)) :=
  c.listing #["list-sessions", "-F", "#{session_id}"] (Id.parse? .session) options

/-- Lists window IDs for all placements. Linked windows can occur more than once. -/
def listWindows (c : Control) (options : RequestOptions := {}) :
    TmuxIO (Receipt (Array WindowId)) :=
  c.listing #["list-windows", "-a", "-F", "#{window_id}"] (Id.parse? .window) options

/-- Lists contextual pane IDs and widths. For unique physical panes use {name}`Snapshot.panes`. -/
def listPanes (c : Control) (options : RequestOptions := {}) :
    TmuxIO (Receipt (Array (PaneId × Nat))) :=
  let decode := fun (line : String) => do
    let [id, cells] := line.splitOn ":" | none
    return (← Id.parse? .pane id, ← decimal? cells)
  c.listing #["list-panes", "-a", "-F", "#{pane_id}:#{pane_width}"] decode options

/-- Reads the encoding negotiated at attachment and verifies the window that supplied it. -/
def windowLayout (c : Control) (w : WindowRef) (options : RequestOptions := {}) :
    TmuxIO (Receipt Layout) := do
  let b ← budget options
  checkRef c.parent w
  let args := #["display-message", "-p", "-t", w.id.render, "#{window_id}:#{window_layout}"]
  let block ← c.exchange b args
  let line ← scalar block
  let expected := w.id.render ++ ":"
  unless line.startsWith expected do throw (.stale w.id.render)
  let source := (line.drop expected.length).toString
  let layout ← TmuxIO.ofExcept (Native.layoutSource c.parent.daemon.version source)
  let encoding := if c.options.newLayouts then LayoutEncoding.json else .legacy
  unless layout.encoding == encoding do throw (.protocol "unexpected negotiated layout")
  b.check "control layout" .response
  return ⟨block.guard, layout⟩

/-- Checks a typed command's exact success body. Unexpected output leaves the effect uncertain. -/
private def mutate (c : Control) (target : PaneRef) (cmd : Command Unit)
    (options : RequestOptions) : TmuxIO (Receipt Unit) := do
  let b ← budget options
  checkRef c.parent target
  let id := some target.id.render
  let block ← c.exchange b cmd.words true id
  unless block.body.isEmpty do
    throw (.uncertain (c.failure (cmd.words[0]?.getD "control") true id) "unexpected output")
  return ⟨block.guard, ← TmuxIO.ofExcept (cmd.decode block.body)⟩

/-- Sets one pane title with the same literal and version checks as the subprocess builder. -/
def setPaneTitle (c : Control) (target : PaneRef) (title : String)
    (options : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  c.mutate target (← TmuxIO.ofExcept (Command.setPaneTitle target.id title)) options

/-- Sends a single literal argument without an Enter key or implicit shell evaluation. -/
def sendText (c : Control) (target : PaneRef) (text : String) (options : RequestOptions := {}) :
    TmuxIO (Receipt Unit) :=
  c.mutate target (Command.sendText target.id text) options

/-- Sends explicit key tokens, including Enter only when requested. -/
def sendKeys (c : Control) (target : PaneRef) (keys : Array Key)
    (options : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  c.mutate target (← TmuxIO.ofExcept (Command.sendKeys target.id keys)) options

/-- Controls one pane's delivery on an events client. Suppressed data can be lost. -/
inductive OutputMode where
  /-- Starts forwarding at the current offset. -/
  | on
  /--
  Suspends forwarding. If all attached clients turn output off, tmux can stop reading the
  pane until one resumes. Data already queued for the application remains readable.
  -/
  | off
  /-- Asks tmux to pause the pane and report a pause notification. -/
  | pause
  /-- Continues delivery after a pause, with a possible gap. -/
  | resume
deriving Repr, DecidableEq, BEq

/--
Changes output delivery on this attachment only. A receipt confirms the refresh command.
A pane that disappears concurrently can make that command a no-op. The ordered bytes
mode refuses requests that would intentionally create a gap.
-/
def setOutput (c : Control) (target : PaneRef) (mode : OutputMode)
    (options : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget options
  checkRef c.parent target
  TmuxIO.ofExcept (c.parent.daemon.version.require .controlPaneOff)
  unless c.options.delivery == .events do throw (.invalid "output changes need an events client")
  let id := target.id.render
  let (flag, notice) := match mode with
    | .on => ("on", none)
    | .off => ("off", none)
    | .pause => ("pause", some ("%pause " ++ id))
    | .resume => ("continue", some ("%continue " ++ id))
  let words := #["refresh-client", "-t", c.clientName, "-A", id ++ ":" ++ flag]
  let block ← c.exchange b words true (some id) notice
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "refresh-client" true (some id)) "unexpected refresh output")
  return ⟨block.guard, ()⟩

end Control

namespace Connection

/--
Opens a qualified session attachment and collects its exit status and bounded diagnostics
independently of the callback. A guarded error can leave the client usable and later cause
exit status one. The setup deadline covers attachment, subscription and the identity barrier.
-/
def withControlReport (c : Connection) (session : SessionRef) (opts : Control.Options)
    (body : Control → TmuxIO α) : BaseIO (Control.Report α) := do
  let b ← Internal.budget opts.request
  let running ← (Control.startClient c session opts b).toBaseIO
  match running with
  | .error e => return { body := .error e }
  | .ok run =>
    let control : Control := ⟨s!"client-{run.child.pid}", session, opts, c, run.channel⟩
    let result ← (control.ready b *> body control).toBaseIO
    let done ← BaseIO.asTask (Internal.Channel.shutdown run result) .dedicated
    return done.get

/--
Attaches one managed control client on tmux 3.7 or newer. Each invocation qualifies a
fresh client and creates a separate subscription. Closing the scope invalidates the handle.
Use {name}`Connection.withControlReport` to inspect shutdown after a command error.
-/
def withControl (c : Connection) (session : SessionRef) (opts : Control.Options)
    (body : Control → TmuxIO α) : TmuxIO α := do
  TmuxIO.ofExcept (← c.withControlReport session opts body).result

end Connection
end Tmux
