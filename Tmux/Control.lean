module

public import Tmux.Control.Channel
import all Tmux.Control.Transport
import all Tmux.Support.Native
public import Tmux.Client
import all Tmux.Scope
import all Tmux.Options
import all Tmux.Buffers
import all Tmux.Plan
import all Tmux.Capture

/-! Optional, session-scoped tmux control mode, statically indexed by delivery contract.
Snapshot and command operations run on the attached control client without spawning subprocesses.
Use a fresh attachment to reconnect. No command is replayed. -/

public section
namespace Tmux

/-- One validated control client. Only a {name}`Connection` can issue this handle. -/
structure Control (mode : Control.Delivery := .events) where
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
private def failure {mode : Delivery} (c : Control mode) (verb : String) (effect := false)
    (target : Option String := none) : Failure :=
  let daemon := c.parent.daemon
  { command := verb, stage := .dispatch, uncertain := effect, target
    daemon := some (daemon.pid, daemon.started, toString daemon.version) }

/-- Checks the issuing scope even for an already attached client. -/
private def validate {mode : Delivery} (c : Control mode) : TmuxIO Unit := do
  checkRef c.parent c.session
  TmuxIO.ofExcept (c.parent.daemon.version.require .control)

/-- Send one already-prepared command line over the control channel. Only internal
{lit}`refresh-client` handshake/suppression helpers call this directly. -/
private def dispatch {mode : Delivery} (c : Control mode) (b : Budget) (args : Array String)
    (effect := false) (target : Option String := none) (notice : Option String := none) :
    TmuxIO Block := do
  c.validate
  let f := c.failure (args[0]?.getD "control") effect target
  Channel.exchange c.channel b f args notice

/-- Executes exactly one reviewed command. Multi-command syntax has no reply slot here. -/
private def exchange {mode : Delivery} (c : Control mode) (b : Budget) (args : Array String)
    (effect := false) (target : Option String := none) (notice : Option String := none)
    (literal := true) : TmuxIO Block := do
  c.validate
  let checked ← TmuxIO.ofExcept (Native.prepare c.parent.daemon.version args literal)
  c.dispatch b checked effect target notice

/-- Executes one unreviewed command after basic validation while preserving control framing. -/
private def exchangeUnchecked {mode : Delivery} (c : Control mode) (b : Budget)
    (args : Array String) (effect := false) (target : Option String := none) :
    TmuxIO Block := do
  c.validate
  let checked ← TmuxIO.ofExcept (Native.prepareUnchecked c.parent.daemon.version args)
  c.dispatch b checked effect target

/-- Only accepts a single LF-terminated observation with no surrounding output. -/
private def scalar (block : Block) : TmuxIO String := do
  let some text := String.fromUTF8? block.body | throw (.protocol "non-text control reply")
  let [value, ""] := text.splitOn "\n" | throw (.protocol "expected a single control row")
  return value

/-- Confirms subscription processing with a subsequent identity check on the same client. -/
private def ready {mode : Delivery} (c : Control mode) (b : Budget) : TmuxIO Unit := do
  let attach ← Channel.waitReply c.channel b (c.failure "attach-session")
  unless !attach.guard.fromClient && attach.body.isEmpty do
    throw (.protocol "invalid attachment receipt")
  let fields := "#{pane_id}/#{pane_width}/#{pane_height}/#{pane_active}/#{pane_dead}"
  let titleExpr := if c.parent.daemon.version.atLeast (.stable 7) then
      "#{q/a:pane_title}"
    else
      "#{q:pane_title}"
  let sub := "libtmux:%*:" ++ fields ++ "/" ++ titleExpr
  let ack ← c.dispatch b #["refresh-client", "-t", c.clientName, "-B", sub]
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
  withClient c b "attach-session" fun _ exe flags => do
    let args := flags ++ #["-C", "attach-session", "-t", session.id.render, "-f", mode]
    Channel.start exe args opts session.id

/-- Awaits the next queued event on the gate. Cancelling this wait leaves the client usable. -/
private def next {mode : Delivery} (c : Control mode) (request : RequestOptions) :
    TmuxIO Event := do
  let b ← budget request
  c.validate
  let ready : BaseIO Bool := c.channel.state.atomically do
    let s ← get
    return s.closing || !s.events.isEmpty || s.terminal.isSome
  repeat
    b.check "wait for control event"
    if let some item ← Channel.pop c.channel then return item
    awaitGate c.channel.gate ready b.untilMs b.cancel
  throw (.protocol "event queue unavailable")

/-- Reads one ordered raw notification or generated block from an events attachment. -/
def nextEvent (c : Control .events) (request : RequestOptions := {}) : TmuxIO Event :=
  c.next request

/--
Returns a chunk of ordered process bytes for one pane on this session's bytes attachment.
A gap or overflowing queue ends delivery. A new attachment begins a new stream.
-/
def nextOutput (c : Control .bytes) (request : RequestOptions := {}) : TmuxIO Output := do
  let .output item ← c.next request | throw (.protocol "unexpected byte stream event")
  return item

/-- Fetch one schema over the control channel and decode its guarded reply. -/
private def fetchSchema {mode : Delivery} (c : Control mode) (b : Budget)
    {k : Format.Source} {α : Type} (schema : Format.Schema k α) :
    TmuxIO (Guard × Array α) := do
  let block ← c.exchange b schema.command
  let rows ← TmuxIO.ofExcept (schema.decode block.body { bytes := b.stdoutLimit })
  return (block.guard, rows)

/-- Acquire all four listings over the control channel with strictly increasing guards. -/
private def acquireSnapshot {mode : Delivery} (c : Control mode) (b : Budget) :
    TmuxIO Snapshot := do
  let start ← IO.monoMsNow
  let (gs, sessions) ← c.fetchSchema b Format.sessions
  let (gw, windows) ← c.fetchSchema b Format.windows
  let (gp, panes) ← c.fetchSchema b Format.panes
  let (gc, clients) ← c.fetchSchema b Format.clients
  unless gs.fromClient && gw.fromClient && gp.fromClient && gc.fromClient &&
      gs.number < gw.number && gw.number < gp.number && gp.number < gc.number do
    throw (.protocol "control snapshot guards out of order")
  let graph ← TmuxIO.ofExcept (Snapshot.ofListings ⟨sessions, windows, panes, clients⟩)
  b.check "snapshot" .response
  return observed c.parent graph start (← IO.monoMsNow)

/-- Shared budgeted snapshot acquisition over the control channel. -/
private def snapshotWithBudget {mode : Delivery} (c : Control mode) (b : Budget) :
    TmuxIO Snapshot := do
  c.validate
  let v := c.parent.daemon.version
  TmuxIO.ofExcept (Format.sessions.validate v)
  TmuxIO.ofExcept (Format.windows.validate v)
  TmuxIO.ofExcept (Format.panes.validate v)
  TmuxIO.ofExcept (Format.clients.validate v)
  try c.acquireSnapshot b catch e =>
    match e with
    | .observation _ => c.acquireSnapshot b
    | _ => throw e

/--
Read sessions, window links, panes and attached clients over this control client without
launching any subprocess. Validates all schemas first, requires strictly increasing guard
numbers across the four listings and retries once within the budget on {name}`Error.observation`.
-/
def snapshot {mode : Delivery} (c : Control mode) (request : RequestOptions := {}) :
    TmuxIO Snapshot := do
  c.snapshotWithBudget (← budget request)

/--
Acquires a fresh full snapshot over the control client initially, then after one or more
changes observed by this session's attachment. Several notifications can trigger a single read.
Changes outside the attached session need not trigger a read. No subprocess is launched.
-/
def nextSnapshot (c : Control .snapshots) (request : RequestOptions := {}) :
    TmuxIO Snapshot := do
  let b ← budget request
  c.validate
  let ready : BaseIO Bool := c.channel.state.atomically do
    let s ← get
    return s.closing || s.dirty || s.terminal.isSome
  repeat
    b.check "wait for control change"
    let dirty ← c.channel.state.atomically do
      let s ← get
      if s.closing then throw Error.closed
      if let some e := s.terminal then throw e
      if s.dirty then set { s with dirty := false }
      return s.dirty
    if dirty then break
    awaitGate c.channel.gate ready b.untilMs b.cancel
  try
    c.snapshotWithBudget b
  catch e =>
    c.channel.state.atomically do modify fun s => { s with dirty := true }
    c.channel.gate.broadcast
    throw e

/-- Parses the complete line-safe ID grammar before associating a listing with its receipt. -/
private def listing {mode : Delivery} (c : Control mode) (args : Array String)
    (parse : String → Option α) (request : RequestOptions) : TmuxIO (Receipt (Array α)) := do
  let b ← budget request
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
def listSessions {mode : Delivery} (c : Control mode) (request : RequestOptions := {}) :
    TmuxIO (Receipt (Array SessionId)) :=
  c.listing #["list-sessions", "-F", "#{session_id}"] (Id.parse? .session) request

/-- Lists window IDs for all placements. Linked windows can occur more than once. -/
def listWindows {mode : Delivery} (c : Control mode) (request : RequestOptions := {}) :
    TmuxIO (Receipt (Array WindowId)) :=
  c.listing #["list-windows", "-a", "-F", "#{window_id}"] (Id.parse? .window) request

/-- Lists contextual pane IDs and widths. For unique physical panes use {name}`Snapshot.panes`. -/
def listPanes {mode : Delivery} (c : Control mode) (request : RequestOptions := {}) :
    TmuxIO (Receipt (Array (PaneId × Nat))) :=
  let decode := fun (line : String) => do
    let [id, cells] := line.splitOn ":" | none
    return (← Id.parse? .pane id, ← decimal? cells)
  c.listing #["list-panes", "-a", "-F", "#{pane_id}:#{pane_width}"] decode request

/-- Reads the negotiated layout encoding for one window within the caller's budget. -/
private def readLayout {mode : Delivery} (c : Control mode) (w : WindowRef) (b : Budget) :
    TmuxIO (Guard × Layout) := do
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
  return (block.guard, layout)

/-- Reads the encoding negotiated at attachment and verifies the window that supplied it. -/
def windowLayout {mode : Delivery} (c : Control mode) (w : WindowRef)
    (request : RequestOptions := {}) : TmuxIO (Receipt Layout) := do
  let (guard, layout) ← c.readLayout w (← budget request)
  return ⟨guard, layout⟩

/-- Executes a {name}`Command` returning no body. Unexpected output leaves the effect uncertain. -/
private def emptyCommand {mode : Delivery} (c : Control mode) (b : Budget)
    (cmd : Command Unit) (target : Option String := none) (literal := true) :
    TmuxIO (Receipt Unit) := do
  let block ← c.exchange b cmd.words cmd.effect target none literal
  unless block.body.isEmpty do
    throw (.uncertain (c.failure (cmd.words[0]?.getD "control") cmd.effect target)
      "unexpected output")
  return ⟨block.guard, ← TmuxIO.ofExcept (cmd.decode block.body)⟩

/-- Executes a {name}`Command` returning a newly created native ID and binds it to the parent. -/
private def submitRef {mode : Delivery} (c : Control mode) (b : Budget) {k : Kind}
    (cmd : Command (Id k)) (target : Option String := none) : TmuxIO (Receipt (Ref k)) := do
  let block ← c.exchange b cmd.words cmd.effect target
  match cmd.decode block.body with
  | .ok id => return ⟨block.guard, bindRef c.parent id⟩
  | .error e =>
    throw (.uncertain (c.failure (cmd.words[0]?.getD "control") cmd.effect target) (toString e))

/-- Checks a typed pane command's empty body and returns its control receipt. -/
private def mutate {mode : Delivery} (c : Control mode) (target : PaneRef) (cmd : Command Unit)
    (request : RequestOptions) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  checkRef c.parent target
  c.emptyCommand b cmd (some target.id.render)

/-- Checks a reference and executes a no-body {name}`Command` against it. -/
private def refCommand {mode : Delivery} (c : Control mode) {k : Kind} (target : Ref k)
    (cmd : Command Unit) (request : RequestOptions) (literal := true) :
    TmuxIO (Receipt Unit) := do
  let b ← budget request
  checkRef c.parent target
  c.emptyCommand b cmd (some target.id.render) literal

/-- Creates a detached session and returns bound session, window and pane handles. -/
def createSession {mode : Delivery} (c : Control mode) (opts : SessionOptions)
    (request : RequestOptions := {}) : TmuxIO (Receipt CreatedSession) := do
  let b ← budget request
  let cmd ← TmuxIO.ofExcept (Command.newSession opts)
  let block ← c.exchange b cmd.words cmd.effect
  match cmd.decode block.body with
  | .ok ids => return ⟨block.guard, bindSession c.parent ids⟩
  | .error e =>
    throw (.uncertain (c.failure (cmd.words[0]?.getD "control") cmd.effect none) (toString e))

/-- Destroys the session and any windows with no other placements. -/
def killSession {mode : Delivery} (c : Control mode) (s : SessionRef)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.refCommand s (Command.killSession s.id) request

/-- Renames the session by identity while keeping hashes literal. -/
def renameSession {mode : Delivery} (c : Control mode) (s : SessionRef) (name : String)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.refCommand s (Command.renameSession s.id name) request

/-- Creates a new window in {lit}`session` and returns bound window and pane handles. -/
def newWindow {mode : Delivery} (c : Control mode) (session : SessionRef)
    (opts : WindowOptions := {}) (request : RequestOptions := {}) :
    TmuxIO (Receipt CreatedWindow) := do
  let b ← budget request
  checkRef c.parent session
  let cmd ← TmuxIO.ofExcept (Command.newWindow session.id opts)
  let block ← c.exchange b cmd.words cmd.effect (some session.id.render)
  match cmd.decode block.body with
  | .ok ids => return ⟨block.guard, bindWindow c.parent ids⟩
  | .error e =>
    throw (.uncertain (c.failure (cmd.words[0]?.getD "control") cmd.effect (some session.id.render))
      (toString e))

/-- Destroys the physical window and every placement of it. -/
def killWindow {mode : Delivery} (c : Control mode) (w : WindowRef)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.refCommand w (Command.killWindow w.id) request

/-- Renames the physical window in all placements while keeping hashes literal. -/
def renameWindow {mode : Delivery} (c : Control mode) (w : WindowRef) (name : String)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.refCommand w (Command.renameWindow w.id name) request

/-- Selects a physical window in its active session context. -/
def selectWindow {mode : Delivery} (c : Control mode) (w : WindowRef)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.refCommand w (Command.selectWindow w.id) request

/-- Splits a pane once and returns a bound {name}`PaneRef` receipt without a second lookup. -/
def splitPane {mode : Delivery} (c : Control mode) (pane : PaneRef) (opts : SplitOptions := {})
    (request : RequestOptions := {}) : TmuxIO (Receipt PaneRef) := do
  let b ← budget request
  checkRef c.parent pane
  let cmd ← TmuxIO.ofExcept (Command.splitPane pane.id opts)
  c.submitRef b cmd (some pane.id.render)

/-- Removes a pane from its window, including every linked appearance. -/
def killPane {mode : Delivery} (c : Control mode) (pane : PaneRef)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.refCommand pane (Command.killPane pane.id) request

/-- Selects one pane in its window. -/
def selectPane {mode : Delivery} (c : Control mode) (pane : PaneRef)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.refCommand pane (Command.selectPane pane.id) request

/-- Resizes one pane along a direction by a positive cell count. -/
def resizePane {mode : Delivery} (c : Control mode) (pane : PaneRef) (dir : ResizeDirection)
    (amount : Cells) (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.mutate pane (Command.resizePane pane.id dir amount) request

/-- Swaps two distinct panes. Set {lit}`follow` to move focus to the swapped position. -/
def swapPane {mode : Delivery} (c : Control mode) (source destination : PaneRef)
    (follow := false) (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  checkRef c.parent source
  checkRef c.parent destination
  c.emptyCommand b (← TmuxIO.ofExcept (Command.swapPane source.id destination.id follow))
    (some source.id.render)

/-- Clears scrollback history on one pane. -/
def clearHistory {mode : Delivery} (c : Control mode) (pane : PaneRef)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.mutate pane (Command.clearHistory pane.id) request

/-- Applies a named layout to a window. Mirrored layouts require 3.5. -/
def selectLayout {mode : Delivery} (c : Control mode) (w : WindowRef) (layout : NamedLayout)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.refCommand w (Command.targeted "select-layout" w.id #[layout.token]) request

/-- Applies a validated layout over the control channel after verifying pane assignments
and matching the attachment's negotiated layout encoding. -/
def applyLayout {mode : Delivery} (c : Control mode) (w : WindowRef) (desired : Layout)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  c.validate
  checkRef c.parent w
  let version := c.parent.daemon.version
  TmuxIO.ofExcept (validateApplyDesired version desired)
  let current ← (c.readLayout w b).map Prod.snd
  TmuxIO.ofExcept (validateApplyCurrent version w.id current desired)
  c.emptyCommand b (Command.targeted "select-layout" w.id #[desired.source])
    (some w.id.render) false

/-- Sets one pane title with the same literal and version checks as the subprocess builder. -/
def setPaneTitle {mode : Delivery} (c : Control mode) (target : PaneRef) (title : String)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  c.mutate target (← TmuxIO.ofExcept (Command.setPaneTitle target.id title)) request

/-- Sends a single literal argument without an Enter key or implicit shell evaluation. -/
def sendText {mode : Delivery} (c : Control mode) (target : PaneRef) (text : String)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) :=
  c.mutate target (Command.sendText target.id text) request

/-- Sends explicit key tokens, including Enter only when requested. -/
def sendKeys {mode : Delivery} (c : Control mode) (target : PaneRef) (keys : Array Key)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  c.mutate target (← TmuxIO.ofExcept (Command.sendKeys target.id keys)) request

/-- Executes one typed {name}`Command` directly over this control client. -/
def run {mode : Delivery} (c : Control mode) {α : Type} (cmd : Command α)
    (request : RequestOptions := {}) : TmuxIO (Receipt α) := do
  let b ← budget request
  let block ← c.exchange b cmd.words cmd.effect
  match cmd.decode block.body with
  | .ok value => return ⟨block.guard, value⟩
  | .error e =>
    if !cmd.effect then throw e
    throw (.uncertain (c.failure (cmd.words[0]?.getD "control") cmd.effect none) (toString e))

/-- Reads a metadata projection in native listing order with zero subprocesses. -/
def project {mode : Delivery} (c : Control mode) {k : Format.Source} {α : Type}
    (schema : Format.Schema k α) (request : RequestOptions := {}) :
    TmuxIO (Receipt (Array α)) := do
  let b ← budget request
  c.validate
  TmuxIO.ofExcept (schema.validate c.parent.daemon.version)
  let (guard, rows) ← c.fetchSchema b schema
  b.check "project" .response
  return ⟨guard, rows⟩

/-- Captures raw grid bytes from one pane over the control channel. Control guards isolate
hook blocks, so no hook preamble is required; a retained dead pane returns its stored grid. -/
def captureBytes {mode : Delivery} (c : Control mode) (pane : PaneRef)
    (opts : CaptureOptions := {}) (request : RequestOptions := {}) :
    TmuxIO (Receipt ByteArray) := do
  let b ← budget request
  checkRef c.parent pane
  let args := captureArgs pane.id.render opts
  let block ← c.exchange b args false (some pane.id.render)
  b.check "capture" .response
  return ⟨block.guard, block.body⟩

/-- Captures UTF-8 screen text from one pane over the control channel. -/
def captureText {mode : Delivery} (c : Control mode) (pane : PaneRef)
    (opts : CaptureOptions := {}) (request : RequestOptions := {}) :
    TmuxIO (Receipt String) := do
  let receipt ← c.captureBytes pane opts request
  return ⟨receipt.guard, ← TmuxIO.ofExcept (text "capture-pane" receipt.value)⟩

/-- Polls joined screen text over the control channel with zero subprocesses. -/
def waitForText {mode : Delivery} (c : Control mode) (pane : PaneRef) (needle : String)
    (request : RequestOptions := {}) : TmuxIO String := do
  let b ← budget request
  if needle.isEmpty then throw (.invalid "empty wait condition")
  repeat
    b.check "wait for text"
    checkRef c.parent pane
    let block ← c.exchange b (captureArgs pane.id.render { joinWrapped := true }) false
      (some pane.id.render)
    let screen ← TmuxIO.ofExcept (text "capture-pane" block.body)
    b.check "wait for text" .response
    if screen.contains needle then return screen
    pause b.untilMs 10 b.cancel
  throw (.protocol "wait ended without a result")

/-- Submits one reviewed native command over the control channel. -/
def raw {mode : Delivery} (c : Control mode) (words : Array String)
    (request : RequestOptions := {}) : TmuxIO (Receipt NativeOutput) := do
  let b ← budget request
  let block ← c.exchange b words true
  return ⟨block.guard, ⟨block.body⟩⟩

/-- Submits one unreviewed native command over the control channel after basic validation. -/
def rawUnchecked {mode : Delivery} (c : Control mode) (words : Array String)
    (request : RequestOptions := {}) : TmuxIO (Receipt NativeOutput) := do
  let b ← budget request
  let block ← c.exchangeUnchecked b words true
  return ⟨block.guard, ⟨block.body⟩⟩

/-- Sets one typed option over the control channel without subprocess launches. -/
def setOption {mode : Delivery} {α : Type} (c : Control mode) (scope : OptionScope)
    (key : OptionKey α) (value : α) (append := false) (request : RequestOptions := {}) :
    TmuxIO (Receipt Unit) := do
  let b ← budget request
  let (flags, id) ← location c.parent scope
  let mode := if append then #["-a"] else #[]
  let words := #["set-option"] ++ flags ++ mode ++ #["--", key.token, key.encode value]
  let block ← c.exchange b words true id
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "set-option" true id) "unexpected output")
  return ⟨block.guard, ()⟩

/-- Removes a local option override over the control channel. -/
def unsetOption {mode : Delivery} {α : Type} (c : Control mode) (scope : OptionScope)
    (key : OptionKey α) (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  let (flags, id) ← location c.parent scope
  let block ← c.exchange b (#["set-option", "-u"] ++ flags ++ #["--", key.token]) true id
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "set-option" true id) "unexpected output")
  return ⟨block.guard, ()⟩

/-- Reads one typed option over the control channel. -/
def getOption {mode : Delivery} {α : Type} (c : Control mode) (scope : OptionScope)
    (key : OptionKey α) (inheritValue := false) (request : RequestOptions := {}) :
    TmuxIO (Receipt (Option α)) := do
  let b ← budget request
  let (flags, id) ← location c.parent scope
  let includeParent := if inheritValue then #["-A"] else #[]
  let words := #["show-options", "-qv"] ++ flags ++ includeParent ++ #["--", key.token]
  let block ← c.exchange b words false id
  if block.body.isEmpty then return ⟨block.guard, none⟩
  let raw ← TmuxIO.ofExcept (printed block.body)
  let decoded ← TmuxIO.ofExcept (key.decode (← TmuxIO.ofExcept (text key.token raw)))
  return ⟨block.guard, some decoded⟩

/-- Installs a hook program over the control channel. -/
def setHook {mode : Delivery} (c : Control mode) (scope : HookScope) (hook : Hook)
    (program : String) (updateMode : HookUpdate := .replace) (request : RequestOptions := {}) :
    TmuxIO (Receipt Unit) := do
  let b ← budget request
  let (flags, id) ← hookLocation c.parent scope
  let args := if updateMode == .append then #["-a"] else #[]
  let suffix := match updateMode with | .slot n => some n | _ => none
  let words := #["set-hook"] ++ flags ++ args ++ #["--", hookName hook suffix, program]
  let block ← c.exchange b words true id
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "set-hook" true id) "unexpected output")
  return ⟨block.guard, ()⟩

/-- Reads a hook array over the control channel. -/
def getHooks {mode : Delivery} (c : Control mode) (scope : HookScope) (hook : Hook)
    (request : RequestOptions := {}) : TmuxIO (Receipt (Option (Array HookEntry))) := do
  let b ← budget request
  let (flags, id) ← hookLocation c.parent scope
  let block ← c.exchange b (#["show-hooks"] ++ flags ++ #["--", hook.token]) false id
  return ⟨block.guard, ← TmuxIO.ofExcept (parseHooks hook block.body)⟩

/-- Removes a hook entry or complete override over the control channel. -/
def unsetHook {mode : Delivery} (c : Control mode) (scope : HookScope) (hook : Hook)
    (index : Option Nat := none) (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  let (flags, id) ← hookLocation c.parent scope
  let words := #["set-hook", "-u"] ++ flags ++ #["--", hookName hook index]
  let block ← c.exchange b words true id
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "set-hook" true id) "unexpected output")
  return ⟨block.guard, ()⟩

/-- Stores nonempty text in a named paste buffer over the control channel. -/
def setBuffer {mode : Delivery} (c : Control mode) (name content : String)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  Connection.bufferName name
  let block ← c.exchange b (Connection.writeBuffer name content) true
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "set-buffer" true none) "unexpected output")
  return ⟨block.guard, ()⟩

/-- Deletes a named paste buffer over the control channel (requires 3.4+). -/
def deleteBuffer {mode : Delivery} (c : Control mode) (name : String)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  Connection.bufferName name
  let block ← c.exchange b #["delete-buffer", "-b", name] true
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "delete-buffer" true none) "unexpected output")
  return ⟨block.guard, ()⟩

/-- Renames a named paste buffer over the control channel (requires 3.4+). -/
def renameBuffer {mode : Delivery} (c : Control mode) (name newName : String)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  Connection.bufferName name
  Connection.bufferName newName
  let block ← c.exchange b #["set-buffer", "-b", name, "-n", newName] true
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "set-buffer" true none) "unexpected output")
  return ⟨block.guard, ()⟩

/-- Pastes an existing named buffer into a pane over the control channel. -/
def pasteBuffer {mode : Delivery} (c : Control mode) (target : PaneRef) (name : String)
    (deleteAfter := false) (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  checkRef c.parent target
  Connection.bufferName name
  let block ← c.exchange b (Connection.paste target.id name deleteAfter) true
    (some target.id.render)
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "paste-buffer" true (some target.id.render)) "unexpected output")
  return ⟨block.guard, ()⟩

/-- Probe whether an exact session name exists over the control channel. -/
def hasSession {mode : Delivery} (c : Control mode) (name : String)
    (request : RequestOptions := {}) : TmuxIO (Receipt Bool) := do
  let b ← budget request
  if name.isEmpty || name.contains '\x00' then throw (.invalid "empty or NUL session name")
  let block ← c.exchange b #["list-sessions", "-F", "#{session_name}"] false
  let some text := String.fromUTF8? block.body | throw (.protocol "invalid UTF-8 in session list")
  if text.isEmpty then return ⟨block.guard, false⟩
  let trimmed := if text.endsWith "\n" then (text.dropEnd 1).toString else text
  return ⟨block.guard, (trimmed.splitOn "\n").contains name⟩

/-- Displays a popup window over the control channel. Refuses calls with neither
{name}`PopupOptions.client` nor {name}`PopupOptions.closeExisting` because tmux ignores popups on
control-mode clients ({lit}`CLIENT_CONTROL`). -/
def displayPopup {mode : Delivery} (c : Control mode) (opts : PopupOptions)
    (target : Option PaneRef := none) (request : RequestOptions := {}) :
    TmuxIO (Receipt Unit) := do
  if opts.client.isNone && !opts.closeExisting then
    throw (.invalid "displayPopup over control mode requires client or closeExisting")
  let b ← budget request
  let id ← match target with
    | some p =>
      checkRef c.parent p
      pure (some p.id)
    | none => pure none
  let cmd ← TmuxIO.ofExcept (Command.displayPopup id opts)
  c.emptyCommand b cmd (id.map Id.render)

/-- Executes a dependent {name}`Plan` step-by-step over the control channel. -/
def runPlan {mode : Delivery} (c : Control mode) (plan : Plan)
    (request : RequestOptions := {}) : TmuxIO PlanReport := do
  let b ← budget request
  Internal.validatePlan c.parent plan
  serialized c.parent b do
    let mut current := plan.start
    let mut results := #[]
    for step in plan.steps do
      let cmd ← TmuxIO.ofExcept (Internal.compileStep current.id step)
      let res ← (do
        let block ← c.exchange b cmd.words cmd.effect (some current.id.render)
        match cmd.decode block.body with
        | .ok optId => pure (optId.map (bindRef c.parent) |>.getD current)
        | .error e =>
          throw (.uncertain (c.failure (cmd.words[0]?.getD "control") cmd.effect
            (some current.id.render)) (toString e)) : TmuxIO PaneRef).toBaseIO
      results := results.push (StepResult.mk results.size current res)
      match res with
      | .ok next => current := next
      | .error _ => break
    return ⟨plan.start, results, current⟩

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
Changes output delivery on an events attachment. A receipt confirms the refresh command.
A pane that disappears concurrently can make that command a no-op. Requires tmux 3.7 or newer.
-/
def setOutput (c : Control .events) (target : PaneRef) (mode : OutputMode)
    (request : RequestOptions := {}) : TmuxIO (Receipt Unit) := do
  let b ← budget request
  checkRef c.parent target
  TmuxIO.ofExcept (c.parent.daemon.version.require .controlPaneOff)
  let id := target.id.render
  let (flag, notice) := match mode with
    | .on => ("on", none)
    | .off => ("off", none)
    | .pause => ("pause", some ("%pause " ++ id))
    | .resume => ("continue", some ("%continue " ++ id))
  let words := #["refresh-client", "-t", c.clientName, "-A", id ++ ":" ++ flag]
  let block ← c.dispatch b words true (some id) notice
  unless block.body.isEmpty do
    throw (.uncertain (c.failure "refresh-client" true (some id)) "unexpected refresh output")
  return ⟨block.guard, ()⟩

end Control

/-- Managed control attachments satisfy {name}`TmuxClient` with guarded {name}`Control.Receipt`
results, preserving compile-time {name}`Control.Delivery` restrictions. -/
instance {mode : Control.Delivery} : TmuxClient (Control mode) Control.Receipt where
  run c {_} cmd options := c.run cmd options
  snapshot c options := c.snapshot options
  project c {_ _} schema options := c.project schema options
  captureBytes c pane opts options := c.captureBytes pane opts options
  captureText c pane opts options := c.captureText pane opts options
  raw c words options := c.raw words options
  rawUnchecked c words options := c.rawUnchecked words options

namespace Connection

/--
Opens a qualified session attachment and collects its exit status and bounded diagnostics
independently of the callback. A guarded error can leave the client usable and later cause
exit status one. The setup deadline covers attachment, subscription and the identity barrier.
-/
def withControlReport (c : Connection) (session : SessionRef) (opts : Control.Options)
    (body : Control opts.delivery → TmuxIO α) : BaseIO (Control.Report α) := do
  let b ← Internal.budget opts.request
  let running ← (Control.startClient c session opts b).toBaseIO
  match running with
  | .error e => return { body := .error e }
  | .ok run =>
    let control : Control opts.delivery :=
      ⟨s!"client-{run.child.pid}", session, opts, c, run.channel⟩
    let result ← (control.ready b *> body control).toBaseIO
    let done ← BaseIO.asTask (Internal.Channel.shutdown run result) .dedicated
    return done.get

/--
Attaches one managed control client on tmux 3.3a or newer. Each invocation qualifies a
fresh client and creates a separate subscription. Closing the scope invalidates the handle.
Use {name}`Connection.withControlReport` to inspect shutdown after a command error.
-/
def withControl (c : Connection) (session : SessionRef) (opts : Control.Options)
    (body : Control opts.delivery → TmuxIO α) : TmuxIO α := do
  TmuxIO.ofExcept (← c.withControlReport session opts body).result

end Connection
end Tmux
