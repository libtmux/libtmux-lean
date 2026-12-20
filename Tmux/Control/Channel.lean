module

public import Tmux.Control.Protocol
public import Tmux.Scope
public import Std.Sync.Channel

/-! One reply slot belongs to the serialized writer. The reader can fill that slot
without taking the writer lock. It also buffers events that arrive before the attachment
barrier. A new attachment always starts with a fresh channel. -/

public section
namespace Tmux

namespace Control

/-- The delivery contract chosen for this attachment's lifetime. -/
inductive Delivery where
  /-- Preserves each notification and generated block, in receive order. -/
  | events
  /-- Coalesces changes into a request for a fresh snapshot. Intermediate states can be lost. -/
  | snapshots
  /-- Preserves ordered pane bytes. An interruption or queue overflow ends the stream. -/
  | bytes
deriving Repr, DecidableEq, BEq

/-- Bounds and negotiation for one attachment. No subscription outlives its callback. -/
structure Options where
  /-- Select one consumption model per client so readers cannot steal each other's messages. -/
  delivery : Delivery := .events
  /-- Opt in to version 2 layouts on tmux 3.8 or newer. -/
  newLayouts : Bool := false
  /-- Maximum number of buffered notifications or pane output chunks. -/
  maxEvents : Nat := 1024
  /-- Limit on retained event payloads in bytes, independent of the reply limit. -/
  eventBytes : Nat := 4 * 1024 * 1024
  /-- Maximum number of submitted calls, including the one currently on the wire. -/
  maxRequests : Nat := 16
  /-- Shared setup budget. Its output limits also bound lines and blocks on this attachment. -/
  request : RequestOptions := {}

/-- The guard belongs to this command even if a hook produced its own intervening block. -/
structure Receipt (α : Type) where
  /-- Matching begin and end identity, including origin. -/
  guard : Guard
  /-- Result after validation by the command-specific decoder. -/
  value : α

/-- Independent callback, delivery and shutdown results for an owned control client. -/
structure Report (α : Type) where
  /-- Includes setup failure if readiness was never established. -/
  body : Except Error α
  /-- Client process status, absent if no child started or exit collection failed. -/
  exitCode : Option UInt32 := none
  /-- Bounded process diagnostics. A guarded command error arrives on stdout instead. -/
  stderr : ByteArray := .empty
  /-- Delivery failure, retained even if the body caught the exception. -/
  terminal : Option Error := none
  /-- Problems shutting down the client and collecting its readers. -/
  cleanup : Array String := #[]

/-- Retains delivery loss on an otherwise successful callback and reports cleanup separately. -/
def Report.result (r : Report α) : Except Error α :=
  let result := match r.body, r.terminal with
    | .ok _, some error => .error error
    | value, _ => value
  if r.cleanup.isEmpty then result
  else .error (.cleanup (match result with | .error e => some e | _ => none) r.cleanup)

end Control

namespace Internal.Channel
open Tmux.Control

/-- The initial attach is the only expected response with the server-origin flag. -/
structure Expected where
  /-- Whether a client input line, rather than attachment, owns the next block. -/
  fromClient : Bool := true
  /-- A 3.7 pause or continue can print its notification inside the requesting block. -/
  notice : Option String := none

/-- Centralizes ownership of the reply slot, interrupt hook and delivery queue. -/
structure State where
  /-- Released before reaping so an escaped client retains no process or read handles. -/
  interrupt : Option (IO Unit)
  /-- In-flight interrupt task joined before {lit}`collect` reaps the control child PID. -/
  stopping : Option (Task Unit) := none
  /-- Set before the writer dispatches a line. -/
  pending : Option Expected := some { fromClient := false }
  /-- Filled at most once for a pending request. A hook can never fill this slot. -/
  reply : Option Block := none
  /-- A handled command failure can make a healthy tmux client exit with status one. -/
  sawError : Bool := false
  /-- Counts queued and running calls even while the writer lock is unavailable. -/
  requests : Nat := 0
  /-- Coalesced change signal. The first watch read always fetches a snapshot. -/
  dirty : Bool := true
  /-- First in, first out. Each entry records its retained payload size. -/
  events : Std.Queue (Event × Nat) := ∅
  /-- Limits the number of queue nodes even for empty payloads. -/
  count : Nat := 0
  /-- Sum of the byte costs of queued items. -/
  bytes : Nat := 0
  /-- First unrecoverable protocol or delivery failure. -/
  terminal : Option Error := none
  /-- No further requests may start once teardown has taken ownership of the child. -/
  closing : Bool := false

/-- The client process handle omits stdin so the owner can deliver EOF before waiting. -/
abbrev Child := IO.Process.Child Pipes

/-- Only the scope supervisor reaps the child. The writer owns one outstanding command. -/
structure Shared where
  /-- Immutable options for this attachment. -/
  options : Options
  /-- Attachment must stay in the requested session even if a second session survives. -/
  session : SessionId
  /-- Short critical sections protect the queues, never a possibly blocking pipe read. -/
  state : Std.Mutex State
  /-- Held from dispatch through consumption of the matching response. -/
  writer : AsyncLock
  /-- Broadcast whenever reply, events, dirty flag, terminal error or closing changes. -/
  gate : Gate
  /-- Unbounded FIFO feeding the single persistent stdin writer task; closed on teardown. -/
  writeQueue : Std.CloseableChannel (ByteArray × IO.Promise (Except IO.Error Unit))

/-- Byte cost of a typed notification payload for queue accounting. -/
private def notificationCost : Notification → Nat
  | .sessionChanged _ name | .sessionRenamed name | .windowRenamed _ name => name.utf8ByteSize
  | .layoutChange _ layout visible flags =>
    layout.utf8ByteSize + visible.utf8ByteSize + flags.utf8ByteSize
  | .clientSessionChanged client _ name => client.utf8ByteSize + name.utf8ByteSize
  | .subscriptionChanged name value => name.utf8ByteSize + value.size
  | .unknown raw => raw.size
  | .sessionsChanged | .windowAdd _ | .windowClose _
  | .unlinkedWindowAdd _ | .unlinkedWindowClose _ | .windowPaneChanged .. => 0

/-- Includes the content of unknown notifications and server-generated command replies. -/
private def cost : Event → Nat
  | .notification n => notificationCost n
  | .exit data => data.size
  | .output data => data.bytes.size
  | .generated b => b.body.size
  | .paused _ | .continued _ => 0

/-- Rejects a silent change in output coverage after the attached session disappears. -/
private def verifySession (session : SessionId) (event : Event) : Except Error Unit := do
  let .notification (.sessionChanged changed _) := event | return
  unless changed == session do throw (.stale session.render)

/-- Applies exactly one delivery contract. Queue overflow is terminal and visible. -/
private def deliver (c : Shared) (s : State) (event : Event) : Except Error State := do
  verifySession c.session event
  match c.options.delivery with
  | .snapshots => return { s with dirty := true }
  | .bytes =>
    match event with
    | .paused _ | .continued _ => throw (.protocol "gap in pane output")
    | .output _ => pure ()
    | _ => return s
  | .events => pure ()
  let n := cost event
  if s.count ≥ c.options.maxEvents || s.bytes + n > c.options.eventBytes then
    throw (.overflow { command := "control events", stage := .response })
  return { s with
    events := s.events.enqueue (event, n)
    count := s.count + 1
    bytes := s.bytes + n }

/-- A server block after attachment is independent of any pending client request. -/
private def routeBlock (c : Shared) (s : State) (block : Block) : Except Error State := do
  if !block.guard.fromClient && !s.pending.any (fun p => !p.fromClient) then
    return ← deliver c s (.generated block)
  let some want := s.pending | throw (.protocol "unsolicited control reply")
  unless want.fromClient == block.guard.fromClient && s.reply.isNone do
    throw (.protocol "wrong control reply origin")
  let next := { s with pending := none, sawError := s.sawError || !block.ok }
  if let some notice := want.notice then
    if block.ok && block.body == (notice ++ "\n").toUTF8 then
      let next ← deliver c next (← notification notice.toUTF8)
      return { next with reply := some { block with body := .empty } }
  return { next with reply := some block }

/-- Only complete guarded blocks can occupy a reply slot. -/
private def route (c : Shared) (s : State) : Frame → Except Error State
  | .event event => deliver c s event
  | .block block => routeBlock c s block

/-- Latches the first failure and abandons a potentially blocked writer without holding the mutex
across signal dispatch. Stores the interrupt task so {lit}`shutdown` joins it before reaping. -/
def fail (c : Shared) (reason : Error) (interrupt := true) : BaseIO Unit := do
  let stop? ← c.state.atomically do
    let s ← get
    if s.closing || s.terminal.isSome then return none
    if interrupt then
      if let some stop := s.interrupt then
        let task ← BaseIO.asTask (discard stop.toBaseIO) .dedicated
        set { s with terminal := some reason, interrupt := none, stopping := some task }
        return some task
    set { s with terminal := some reason, interrupt := if interrupt then none else s.interrupt }
    return none
  discard <| c.writeQueue.close.toBaseIO
  c.gate.broadcast
  if let some task := stop? then let _ := task.get

/-- Routes a frame without waiting for the application to empty its event queue. -/
def receive (c : Shared) (frame : Frame) : BaseIO Bool := do
  let result : Except Error Bool ← c.state.atomically do
    let s ← get
    if s.closing then return .ok true
    if s.terminal.isSome then return .ok false
    match route c s frame with
    | .error e => return .error e
    | .ok next =>
      set next
      return .ok true
  match result with
  | .error e =>
    fail c e
    return false
  | .ok accepted =>
    c.gate.broadcast
    return accepted

/-- A raw reader first sees retained events, then the terminal loss or disconnect. -/
def pop (c : Shared) : TmuxIO (Option Event) :=
  c.state.atomically do
    let s ← get
    if s.closing then throw Error.closed
    if let some ((event, n), rest) := s.events.dequeue? then
      set { s with events := rest, count := s.count - 1, bytes := s.bytes - n }
      return some event
    if let some e := s.terminal then throw e
    return none

end Internal.Channel
end Tmux
