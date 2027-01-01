module

public import Tmux.Command
public import Tmux.Process
import all Tmux.Support.Native
import all Tmux.Model

/-! A scoped Unix connection. Every client uses a Unix socket and {lit}`-N`, pinning the socket
inode locally when the filesystem permits. Internal dispatch helpers remain non-public so
downstream callers cannot forge {lit}`Ref` values. -/

public section
namespace Tmux

/-- A concrete Unix socket path. No operation falls back to an ambient endpoint. -/
structure Endpoint where
  /-- Path to the server's listening socket. -/
  path : System.FilePath
deriving Repr

/-- Policy for borrowing an existing endpoint when socket hard links are disallowed. -/
inductive PinPolicy where
  /-- Require a hard-linked socket pin; fail before dispatching if hard linking fails. -/
  | require
  /-- Probe and address the endpoint directly when hard linking is disallowed. -/
  | fallbackDirect
deriving Repr, DecidableEq, BEq

/-- Explicit settings for borrowing an existing server. -/
structure ConnectOptions where
  /-- The server to borrow. -/
  endpoint : Endpoint
  /-- tmux executable or path. -/
  executable : String := "tmux"
  /-- Budget for connecting. -/
  request : RequestOptions := {}
  /-- Handling when socket hard linking fails (defaults to {name}`PinPolicy.require`). -/
  pinPolicy : PinPolicy := .require

/-- Settings for a new foreground daemon on a unique private socket. -/
structure PrivateOptions where
  /-- Initial session name. -/
  initialSession : String := "main"
  /-- Initial width in cells. -/
  width : Nat := 180
  /-- Initial height in cells. -/
  height : Nat := 40
  /-- Startup program in the first pane. -/
  command : Program := .default
  /-- Optional starting working directory ({lit}`-c`). -/
  directory : Option System.FilePath := none
  /-- tmux executable or path. -/
  executable : String := "tmux"
  /-- Budget for setup including creation of the first session. -/
  request : RequestOptions := {}

/-- The body result survives a separate shutdown failure. -/
structure ScopeReport (α : Type) where
  /-- Result of setup and the caller's body. -/
  body : Except Error α
  /-- All independent teardown diagnostics. -/
  cleanup : Array String

/-- Return a value only on a clean exit. -/
def ScopeReport.result (report : ScopeReport α) : Except Error α :=
  if report.cleanup.isEmpty then report.body
  else .error (.cleanup (match report.body with | .error e => some e | _ => none) report.cleanup)

/-- A live connection to one generation. Closing a borrowed connection leaves its server alone. -/
structure Connection where
  /-- Binds an endpoint and its resource owners only after qualifying the daemon. -/
  private mk ::
  /-- Original address used to detect replacement. -/
  endpoint : Endpoint
  /-- The qualified server. -/
  daemon : Daemon
  /-- Release reported by the client executable before connecting. -/
  clientVersion : Version
  /-- Executable used during qualification and for every request in this scope. -/
  private executable : String
  /--
  Private hard link pinning the observed inode, or {lit}`none` under
  {name}`PinPolicy.fallbackDirect`.
  -/
  private pin : Option System.FilePath
  /--
  Hard-link count observed after linking, or {lit}`0` under {name}`PinPolicy.fallbackDirect`.
  -/
  private pinLinks : UInt64
  /-- Object identity shared with all observations and effect targets from this scope. -/
  private token : IO.Ref Unit
  /-- Latch invalidation on disconnect, known replacement or scope exit. -/
  private closed : IO.Ref Bool
  /-- Whether {lit}`closed` was latched because the qualified daemon could not be reached,
  rather than by the end of the scope. -/
  private lost : IO.Ref Bool
  /-- Keep identity checks and the subsequent client launch together on this connection. -/
  private lock : Internal.AsyncLock
  /-- Serialize plans across their dependent requests while leaving ordinary reads independent. -/
  private sequences : Internal.AsyncLock
  /-- Count qualification and dispatch attempts separately for callers inspecting process cost. -/
  private count : IO.Ref Nat

/-- A typed target issued for one connection and daemon generation. -/
structure Ref (kind : Kind) where
  /-- Binds a typed ID to the observation or creation receipt that supplied it. -/
  private mk ::
  /-- Native ID within the issuing generation. -/
  id : Id kind
  /-- Compare by reference identity to reject a different connection even at the same address. -/
  private token : IO.Ref Unit

/-- Live target for a session operation. -/
abbrev SessionRef := Ref .session
/-- Live target for a physical window. -/
abbrev WindowRef := Ref .window
/-- Live target for a pane operation. -/
abbrev PaneRef := Ref .pane

/-- Bound handles returned when creating a session in one round-trip. -/
structure CreatedSession where
  /-- Newly created session handle. -/
  session : SessionRef
  /-- Initial window handle inside the new session. -/
  window : WindowRef
  /-- Initial pane handle inside the new session's window. -/
  pane : PaneRef

/-- Bound handles returned when creating a window in one round-trip. -/
structure CreatedWindow where
  /-- Newly created window handle. -/
  window : WindowRef
  /-- Initial pane handle inside the new window. -/
  pane : PaneRef

end Tmux
end

namespace Tmux.Internal

/-- A non-starting byte-preserving client, including for commands that normally start a server. -/
def baseArgs (path : System.FilePath) : Array String :=
  #["-S", path.toString, "-N", "-u", "-f", "/dev/null"]

/-- Maximum Unix-domain socket address buffer size in bytes (including trailing NUL). -/
private def maxSocketPathBytes : Nat :=
  if System.Platform.isOSX then 104 else 108

/-- Report whether {lit}`p` fits within a platform Unix-domain socket address buffer. -/
private def pathFits (p : System.FilePath) : Bool :=
  !p.toString.isEmpty && p.toString.utf8ByteSize < maxSocketPathBytes &&
    !p.toString.contains '\x00'

/-- Require a nonempty path with room for the platform Unix-domain socket terminator. -/
private def checkPath (p : System.FilePath) : TmuxIO Unit := do
  unless pathFits p do
    throw (.invalid s!"socket path must fit in a {maxSocketPathBytes}-byte Unix-domain address")

/-- Parse the selected binary's own release before any command can start a daemon. -/
private def clientVersion (exe : String) (b : Budget) : TmuxIO Version := do
  let reply ← run exe #["-V"] "-V" b false .qualify
  let some text := String.fromUTF8? reply.stdout | throw (.identity "client version encoding")
  unless reply.status == 0 && reply.stderr.isEmpty &&
      text.startsWith "tmux " && text.endsWith "\n" do
    throw (.launch "-V" "could not determine tmux executable version")
  let some v := Version.parse? ((text.drop 5).dropEnd 1).toString
    | throw (.identity "invalid client version")
  TmuxIO.ofExcept v.qualify
  return v

-- A deferred parse error reports FORMATs without invoking display-message or an owner hook.
/--
Read a nonce-bound identity tuple through the non-starting client and reject ambiguous replies.
-/
private def probe (exe : String) (path : System.FilePath) (b : Budget) : TmuxIO Daemon := do
  let nonce := s!"lt-{← IO.rand 0 0x7FFFFFFFFFFFFFFF}-"
  let word := nonce ++ "#{version}_#{pid}_#{start_time}_end"
  let o ← run exe (baseArgs path ++ #["run-shell", "-C", word]) "version" b false .qualify
  let failed := Error.identity "unrecognized daemon response"
  let some message := String.fromUTF8? o.stderr | throw failed
  let intro := "unknown command: " ++ nonce
  unless o.status == 1 && o.stdout.isEmpty && message.startsWith intro do throw failed
  let [vs, pid, start, "end\n"] := (message.drop intro.length).toString.splitOn "_"
    | throw failed
  let some v := Version.parse? vs | throw failed
  let some p := decimal? pid | throw failed
  let some t := decimal? start 18446744073709551615 | throw failed
  if p == 0 || t == 0 then throw failed
  TmuxIO.ofExcept v.qualify
  return ⟨v, p, t⟩

/-- Read link metadata without following symlinks, mapping absence to {name}`Error.absent`. -/
private def statNoFollow (path : System.FilePath) : TmuxIO IO.FS.Metadata :=
  IO.toEIO (fun
    | .noFileOrDirectory .. => .absent
    | e => .io e.toString) path.symlinkMetadata

/-- Verify without following symlinks that {lit}`path` names an existing Unix socket. -/
private def requireSocket (path : System.FilePath) : TmuxIO Unit := do
  let info ← statNoFollow path
  unless info.type == .other do throw (.invalid "expected a socket, not a file or symlink")

/-- Hard-link a verified socket into a private pin path without following symlinks. -/
private def linkSocket (source pin : System.FilePath) : TmuxIO UInt64 := do
  -- A hard link pins the inode even when the address is unlinked and reused between clients.
  IO.toEIO (fun e => .identity s!"cannot pin socket on this filesystem: {e}")
    (IO.FS.hardLink source pin)
  let pinned ← statNoFollow pin
  unless pinned.type == .other do throw (.invalid "expected a pinned socket")
  return pinned.numLinks

/-- Check entry presence without following symlinks so dangling symlinks are still seen. -/
private def existsNoFollow (path : System.FilePath) : IO Bool :=
  return (← path.symlinkMetadata.toBaseIO).isOk

/-- Remove a file or symlink if its directory entry exists, without following symlinks. -/
private def removeIfPresent (path : System.FilePath) : IO Unit := do
  if ← existsNoFollow path then IO.FS.removeFile path

/-- Compare link metadata of {lit}`path` and {lit}`pin` against the observed pin link count. -/
private def samePinnedSocket (path pin : System.FilePath) (minLinks : UInt64) : IO Bool := do
  let ep ← path.symlinkMetadata
  let pl ← pin.symlinkMetadata
  return ep.type == .other && pl.type == .other && ep.numLinks == pl.numLinks &&
    pl.numLinks ≥ minLinks && ep.modified == pl.modified

/-- Remove a temporary file and its parent directory if present, ignoring absent paths. -/
private def removePinDir (dir : System.FilePath) : IO Unit := do
  removeIfPresent (dir / "l")
  if ← existsNoFollow dir then IO.FS.removeDir dir

/-- Acquire a same-filesystem socket pin when possible, trying a private {lit}`0700` sibling
directory beside a borrowed endpoint before falling back to {lit}`tempDir` or {name}`PinPolicy`. -/
private def acquirePin (endpoint tempDir : System.FilePath)
    (siblingRef : IO.Ref (Option System.FilePath)) (policy : PinPolicy) (owned : Bool) :
    TmuxIO (Option System.FilePath × UInt64) := do
  requireSocket endpoint
  if !owned then
    if let some parent := endpoint.parent then
      for _ in [:4] do
        let tag ← IO.rand 0 0x7FFFFFFF
        let sibDir := parent / s!".lt-{tag}"
        let sibPin := sibDir / "l"
        if !pathFits sibPin then break
        let mk ← (IO.Process.output {
          cmd := "mkdir", args := #["-m", "0700", "--", sibDir.toString] }).toBaseIO
        if mk matches .ok { exitCode := 0, .. } then
          siblingRef.set (some sibDir)
          match ← (linkSocket endpoint sibPin).toBaseIO with
          | .ok links => return (some sibPin, links)
          | .error e =>
            discard (removePinDir sibDir).toBaseIO
            siblingRef.set none
            if !(e matches .identity _) then throw e
            break
        if !(← TmuxIO.ofIO (existsNoFollow sibDir)) then break
  let tempPin := tempDir / "l"
  if !pathFits tempPin then
    match policy with
    | .fallbackDirect => return (none, 0)
    | .require => checkPath tempPin
  match ← (linkSocket endpoint tempPin).toBaseIO with
  | .ok links => return (some tempPin, links)
  | .error e =>
    match policy, e with
    | .fallbackDirect, .identity _ => return (none, 0)
    | _, _ => throw e

/-- Wait for an owned server to become ready or open an existing endpoint without starting it. -/
private def connect (exe : String) (endpoint : Endpoint) (tempDir : System.FilePath)
    (siblingRef : IO.Ref (Option System.FilePath)) (minLinksRef : IO.Ref UInt64)
    (policy : PinPolicy) (client : Version) (b : Budget) (owner : Option UInt32) :
    TmuxIO Connection := do
  checkPath endpoint.path
  b.check "connect"
  if owner.isSome then
    while !(← endpoint.path.pathExists) do
      b.check "server startup"
      pause b.untilMs 1 b.cancel
  let (pin?, pinLinks) ← acquirePin endpoint.path tempDir siblingRef policy owner.isSome
  minLinksRef.set pinLinks
  let probePath := pin?.getD endpoint.path
  let daemon ← (show TmuxIO Daemon from do
    repeat
      match ← (probe exe probePath b).toBaseIO with
      | .ok d => return d
      | .error (.identity msg) =>
        -- bind(2) publishes the socket before the server enters listen(2).
        if owner.isNone then throw (.identity msg)
        b.check "server startup"
        pause b.untilMs 1 b.cancel
      | .error e => throw e
    throw (.identity "daemon unavailable"))
  if let some pid := owner then
    unless daemon.pid == pid.toNat do throw (.identity "unexpected foreground daemon")
  return ⟨endpoint, daemon, client, exe, pin?, pinLinks, ← IO.mkRef (), ← IO.mkRef false,
    ← IO.mkRef false, ← AsyncLock.new, ← AsyncLock.new, ← IO.mkRef 1⟩

/-- Issue a target only for a checked observation or creation result. -/
private def issued (c : Connection) {k : Kind} (id : Id k) : Ref k := ⟨id, c.token⟩

/-- Bind an ID returned by a qualified control client to its parent connection. -/
def bindRef (c : Connection) {k : Kind} (id : Id k) : Ref k := issued c id

/-- Bind session, window and pane IDs returned by creation to {lit}`c`. -/
def bindSession (c : Connection) (ids : Command.CreatedSessionIds) : CreatedSession :=
  ⟨issued c ids.session, issued c ids.window, issued c ids.pane⟩

/-- Bind window and pane IDs returned by creation to {lit}`c`. -/
def bindWindow (c : Connection) (ids : Command.CreatedWindowIds) : CreatedWindow :=
  ⟨issued c ids.window, issued c ids.pane⟩

/-- Check that the target belongs to this connection and the scope is still open. -/
def checkRef (c : Connection) {k : Kind} (r : Ref k) : TmuxIO Unit := do
  if ← c.closed.get then throw .closed
  unless ← c.token.ptrEq r.token do throw .wrongConnection

/-- Bind an acquired graph to the token of the connection that read it. -/
def observed (c : Connection) (s : Snapshot) (startMs endMs : Nat) : Snapshot :=
  stamp s c.token ⟨startMs, endMs, c.daemon⟩

/-- Check that {lit}`endpoint` still matches the pinned socket inode metadata locally. -/
private def pinValid (c : Connection) : BaseIO Bool := do
  let some pin := c.pin | return false
  return (← (samePinnedSocket c.endpoint.path pin c.pinLinks).toBaseIO).toOption == some true

/-- Refuse every later request because the qualified daemon cannot be reached. -/
private def lose (c : Connection) : BaseIO Unit := do
  c.lost.set true
  c.closed.set true

/-- Run the external {lit}`probe` subprocess to diagnose endpoint replacement or server drift. -/
private def probeEndpoint (c : Connection) (b : Budget) : TmuxIO Unit := do
  c.count.modify (· + 1)
  let current ← try
    if c.pin.isNone then requireSocket c.endpoint.path
    probe c.executable c.endpoint.path b
  catch e => do
    if e matches .identity _ | .unsupportedVersion _ | .absent | .invalid _ then lose c
    throw e
  if current != c.daemon then
    lose c
    throw (.stale "server generation")

/-- Revalidate the public address via local pin metadata, falling back to {lit}`probe` on mismatch.
Only the original pinned inode receives the action. -/
def qualify (c : Connection) (b : Budget) : TmuxIO Unit := do
  if ← c.closed.get then throw .closed
  if ← pinValid c then return
  probeEndpoint c b

/-- Serialize a client operation against one checked generation. The body gets the budget
that is left once the connection is its own. -/
def withClient (c : Connection) (b : Budget) (verb : String)
    (body : Budget → String → Array String → TmuxIO α) : TmuxIO α :=
  b.locked c.lock verb do
    let b ← match b.held with
      | some ms => pure { b with untilMs := (← IO.monoMsNow) + ms, held := none }
      | none => pure b
    qualify c b
    b.check verb
    c.count.modify (· + 1)
    body b c.executable (baseArgs (c.pin.getD c.endpoint.path))

/-- Preserve dependency order across overlapping plans submitted on this connection. -/
def serialized (c : Connection) (b : Budget) (body : TmuxIO α) : TmuxIO α :=
  b.locked c.sequences "plan" body

/-- Attach the checked daemon and requested target to the process failure. -/
def evidence (c : Connection) (id : Option String) (f : Failure) : Failure :=
  { f with
    target := id
    daemon := some (c.daemon.pid, c.daemon.started, toString c.daemon.version) }

/-- Build an uncertain post-dispatch error bound to this connection's daemon. -/
def uncertain (c : Connection) (verb : String) (id : Option String) (reason : String) : Error :=
  .uncertain (evidence c id {
    command := verb, stage := .response, exitCode := some 0, uncertain := true }) reason

/-- Preserve the original failure category when adding identity and target information. -/
private def annotate (c : Connection) (id : Option String) : Error → Error
  | .deadline f => .deadline (evidence c id f)
  | .cancelled f => .cancelled (evidence c id f)
  | .overflow f => .overflow (evidence c id f)
  | .uncertain f reason => .uncertain (evidence c id f) reason
  | e => e

/-- Compile each native item independently so literal separators cannot add another operation. -/
def groupArgs (items : Array (Array String)) : Except Error (Array String) := do
  if items.isEmpty then throw (.invalid "empty native group")
  let mut result := #[]
  for item in items do
    if !result.isEmpty then result := result.push ";"
    result := result ++ (← Command.argv item)
  return result

/-- Match the entire native diagnostic to a requested ID or session slot.
A number alone only identifies a window within the source session. -/
private def namesMissing (text id : String) : Bool :=
  if id.startsWith "%" then text == s!"can't find pane: {id}\n"
  else if id.startsWith "@" then text == s!"can't find window: {id}\n"
  else
    match id.splitOn ":" with
    | [session, slot] =>
      text == s!"can't find session: {session}\n" || text == s!"can't find window: {slot}\n"
    | _ => text == s!"can't find session: {id}\n"

/-- With two possible targets, keep an ambiguous diagnostic as a command failure.
For a single target, retain the native missing-object variants across releases. -/
private def missingTarget (text source : String) (destination : Option String) : Option String :=
  match destination with
  | some other =>
    if namesMissing text source then some source
    else if namesMissing text other then some other
    else none
  | none =>
    if text.startsWith "can't find " || text.startsWith "no such " ||
        text.startsWith "no sessions" then some source
    else none

/-- Dispatch already-validated and grouped argv words on this connection. A hook that fails
makes the client fail after tmux did the work. {lit}`answered` recognizes output that shows
the work was done, and the exit status is then ignored. {lit}`partly` gets what an interrupted
client had printed. -/
private def dispatchChecked (c : Connection) (b : Budget) (argv : Array String)
    (effect : Bool) (target : Option String := none) (destination : Option String := none)
    (answered : ByteArray → Bool := fun _ => false)
    (partly : Option (IO.Ref ByteArray) := none) : TmuxIO ByteArray := do
  let verb := argv[0]?.getD "tmux"
  withClient c b verb fun b exe flags => do
    let reply ← try run exe (flags ++ argv) verb b effect (partly := partly)
      catch e => throw (annotate c target e)
    if reply.status != 0 && !answered reply.stdout then
      let text := (String.fromUTF8? reply.stderr).getD ""
      if reply.stdout.isEmpty &&
          (text.startsWith "no server running on " || text.startsWith "error connecting to ") then
        lose c
        throw .absent
      if let some id := target.bind (missingTarget text · destination) then throw (.stale id)
      let f := evidence c target {
        command := verb, stage := .response,
        exitCode := some reply.status, stderr := reply.stderr }
      if effect && (reply.status == 255 || text.startsWith "server exited" ||
          text.startsWith "lost server") then
        throw (.uncertain { f with uncertain := true } "lost client reply")
      throw (.command f)
    return reply.stdout

/-- Run prevalidated native items with a shared status. -/
def execute (c : Connection) (b : Budget) (items : Array (Array String))
    (effect : Bool) (target : Option String := none) (destination : Option String := none)
    (answered : ByteArray → Bool := fun _ => false)
    (partly : Option (IO.Ref ByteArray) := none) : TmuxIO ByteArray := do
  let checked ← TmuxIO.ofExcept (items.mapM (fun item => Native.prepare c.daemon.version item))
  let argv ← TmuxIO.ofExcept (groupArgs checked)
  dispatchChecked c b argv effect target destination answered partly

/-- Run unreviewed native items after {name}`Native.prepareUnchecked` and {name}`groupArgs`
encoding, preserving liveness, pinning, generation checks, bounded output and error semantics. -/
def executeUnchecked (c : Connection) (b : Budget) (items : Array (Array String))
    (effect : Bool) (target : Option String := none) (destination : Option String := none) :
    TmuxIO ByteArray := do
  let checked ← TmuxIO.ofExcept
    (items.mapM (fun item => Native.prepareUnchecked c.daemon.version item))
  let argv ← TmuxIO.ofExcept (groupArgs checked)
  dispatchChecked c b argv effect target destination

/-- Preserve an uncertain effect when successful output fails to decode. -/
def submit (c : Connection) (b : Budget) (cmd : Command α) (id : Option String := none) :
    TmuxIO α := do
  let bytes ← execute c b #[cmd.words] cmd.effect id
  match cmd.decode bytes with
  | .ok x => return x
  | .error e =>
    if !cmd.effect then throw e
    throw (uncertain c (cmd.words[0]?.getD "tmux") id (toString e))

/-- Submit a command that yields a native ID and bind the result to this connection. -/
def submitRef (c : Connection) (b : Budget) {k : Kind} (cmd : Command (Id k))
    (id : Option String := none) : TmuxIO (Ref k) :=
  return issued c (← submit c b cmd id)

/-- Submit a command that may return a newly created native ID and bind it to this connection. -/
def submitOptRef (c : Connection) (b : Budget) {k : Kind} (cmd : Command (Option (Id k)))
    (id : Option String := none) : TmuxIO (Option (Ref k)) := do
  return (← submit c b cmd id).map (issued c)

end Tmux.Internal

public section
namespace Tmux.Connection

/-- Number of CLI launches requested, including qualification clients. -/
def clientCount (c : Connection) : BaseIO Nat := c.count.get

/-- Resolve an ID from a complete snapshot of this connection. -/
def resolve (c : Connection) (s : Snapshot) {k : Kind} (id : Id k) : TmuxIO (Ref k) := do
  if ← c.closed.get then throw .closed
  unless ← Internal.belongs s c.token do throw .wrongConnection
  unless s.has id do throw (.stale id.render)
  return ⟨id, c.token⟩

/-- Resolve a selected pane. Dispatch checks liveness again. -/
def paneRef (c : Connection) (s : Snapshot) (id : PaneId) := c.resolve s id

/-- Resolve a selected window. -/
def windowRef (c : Connection) (s : Snapshot) (id : WindowId) := c.resolve s id

/-- Resolve a selected session. -/
def sessionRef (c : Connection) (s : Snapshot) (id : SessionId) := c.resolve s id

/--
Require one session via {name}`Selection.one` and resolve it with {name}`Connection.sessionRef`.
-/
def oneSessionRef (c : Connection) (rows : Selection Session) : TmuxIO SessionRef := do
  c.sessionRef rows.snapshot (← rows.one).id

/--
Require one window via {name}`Selection.one` and resolve it with {name}`Connection.windowRef`.
-/
def oneWindowRef (c : Connection) (rows : Selection Window) : TmuxIO WindowRef := do
  c.windowRef rows.snapshot (← rows.one).id

/--
Require one pane via {name}`Selection.one` and resolve it with {name}`Connection.paneRef`.
-/
def onePaneRef (c : Connection) (rows : Selection Pane) : TmuxIO PaneRef := do
  c.paneRef rows.snapshot (← rows.one).id

end Tmux.Connection

namespace Tmux.Selection

/-- Require one row inside {name}`TmuxIO`, converting failures to {name}`Error.selection`. -/
def oneIO (rows : Selection α) : TmuxIO α :=
  rows.one

/-- Allow zero or one row inside {name}`TmuxIO`, mapping ambiguity to {name}`Error.selection`. -/
def oneIO? (rows : Selection α) : TmuxIO (Option α) :=
  rows.one?

end Tmux.Selection
end

namespace Tmux.Internal

/-- Start a foreground daemon with no inherited streams that could hold a client pipe open. -/
private abbrev DaemonIO : IO.Process.StdioConfig :=
  { stdin := .null, stdout := .null, stderr := .null }

/-- Ask the retained child to terminate, then enforce a separate bound on forced shutdown. -/
private def stop (p : IO.Process.Child DaemonIO) : IO (Array String) := do
  if let some _ ← p.tryWait then return #[]
  -- Retain the unreaped direct child, never signal a PID learned from the socket.
  let b ← budget { timeout := 1000 }
  let _ ← (run "kill" #["-TERM", toString p.pid] "terminate" b false .cleanup).toBaseIO
  let finish := (← IO.monoMsNow) + 1500
  while (← IO.monoMsNow) < finish do
    if let some _ ← p.tryWait then return #[]
    pause finish 2
  p.kill
  let forceEnd := (← IO.monoMsNow) + 1000
  while (← IO.monoMsNow) < forceEnd do
    if let some _ ← p.tryWait then return #["foreground daemon required forced termination"]
    pause forceEnd 2
  return #["foreground daemon could not be reaped"]

/-- Remove only the scope's lease and any socket still identified as its own. -/
private def remove (dir : System.FilePath) (siblingDir : Option System.FilePath)
    (owned exposed : Bool) (minLinks : UInt64) : IO Unit := do
  let pin := dir / "l"
  let path := dir / "s"
  let mut mismatch := false
  if owned && (← existsNoFollow path) then
    -- A socket in a caller-visible directory can have been replaced. Leave it alone.
    if exposed then
      let same ← (samePinnedSocket path pin minLinks).toBaseIO
      unless same.toOption == some true do mismatch := true
    unless mismatch do IO.FS.removeFile path
  removeIfPresent pin
  let sibResult ← match siblingDir with
    | some sib => (removePinDir sib).toBaseIO
    | none => pure (.ok ())
  if mismatch then
    throw (IO.userError "server address changed, leaving replacement intact")
  if ← existsNoFollow dir then IO.FS.removeDir dir
  if let .error e := sibResult then throw e

/--
Keep the body result independent from errors while stopping the owner and removing the lease.
-/
private def scope (privateOpts : Option PrivateOptions) (opts : ConnectOptions)
    (f : Connection → TmuxIO α) : BaseIO (ScopeReport α) := do
  if privateOpts.isNone then
    if let .error e ← (checkPath opts.endpoint.path).toBaseIO then
      return ⟨.error e, #[]⟩
  let b ← budget opts.request
  let .ok dir ← IO.FS.createTempDir.toBaseIO
    | return ⟨.error (.io "cannot allocate private socket directory"), #[]⟩
  let siblingDir ← IO.mkRef (none : Option System.FilePath)
  let minLinks ← IO.mkRef (0 : UInt64)
  let daemon ← IO.mkRef (none : Option (IO.Process.Child DaemonIO))
  let exposed ← IO.mkRef false
  let setup : TmuxIO α := do
    let client ← clientVersion opts.executable b
    let mut endpoint := opts.endpoint
    let mut owner := none
    if let some config := privateOpts then
      endpoint := ⟨dir / "s"⟩
      checkPath endpoint.path
      let session ← TmuxIO.ofExcept (Command.newSession {
        name := config.initialSession, width := config.width, height := config.height,
        directory := config.directory, command := config.command })
      let _ ← TmuxIO.ofExcept (Native.prepare client session.words)
      b.check "start daemon"
      let child : IO.Process.Child DaemonIO ← IO.toEIO (fun e => .launch "server" e.toString)
        (IO.Process.spawn { DaemonIO with
          cmd := opts.executable, env := isolatedEnv, setsid := true,
          args := #["-D", "-S", endpoint.path.toString, "-u", "-f", "/dev/null"] })
      daemon.set (some child)
      owner := some child.pid
    let c ← connect opts.executable endpoint dir siblingDir minLinks opts.pinPolicy client b owner
    if let some config := privateOpts then
      let cmd ← TmuxIO.ofExcept (Command.newSession {
        name := config.initialSession, width := config.width, height := config.height,
        directory := config.directory, command := config.command })
      let _ ← submit c b cmd
    exposed.set true
    try f c finally c.closed.set true
  let result ← setup.toBaseIO
  -- A cancelled caller must still reap the daemon and release the lease.
  let teardown ← BaseIO.asTask (do
    let mut issues := #[]
    if let some child ← daemon.get then
      match ← (stop child).toBaseIO with
      | .ok diagnostics => issues := diagnostics
      | .error e => issues := issues.push e.toString
    if let .error e ← (remove dir (← siblingDir.get) privateOpts.isSome (← exposed.get)
        (← minLinks.get)).toBaseIO then
      issues := issues.push e.toString
    pure issues) .dedicated
  return ⟨result, teardown.get⟩

end Tmux.Internal

public section
namespace Tmux

/-- Borrow a running daemon and retain both the body result and teardown diagnostics.
Tries a private sibling pin directory beside the endpoint before the temporary directory or
{name}`ConnectOptions.pinPolicy`. -/
def withConnectionReport (opts : ConnectOptions) (f : Connection → TmuxIO α) :
    BaseIO (ScopeReport α) := Internal.scope none opts f

/--
Borrow an existing endpoint. The caller owns the daemon. The library removes its
temporary socket link when the callback returns and invalidates all issued references.
If pinning fails and {name}`ConnectOptions.pinPolicy` is {name}`PinPolicy.require`, no
commands are sent to an unpinned replacement.

Use {name}`withConnectionReport` to inspect the body result after a cleanup failure.
-/
def withConnection (opts : ConnectOptions) (f : Connection → TmuxIO α) : TmuxIO α := do
  TmuxIO.ofExcept (← withConnectionReport opts f).result

/-- Start a private server and retain the body result even when teardown fails. -/
def withPrivateServerReport (opts : PrivateOptions) (f : Connection → TmuxIO α) :
    BaseIO (ScopeReport α) :=
  Internal.scope (some opts) ⟨⟨""⟩, opts.executable, opts.request, .require⟩ f

/--
Start a foreground daemon with a private socket and run the callback once. Both normal
and exceptional returns stop the owned child and remove its directory. A returned
{name}`Snapshot` remains readable, but its references expire at scope exit.

Use {name}`withPrivateServerReport` when both the callback result and cleanup diagnostics
matter. For a server already running, use {name}`withConnection`.
-/
def withPrivateServer (opts : PrivateOptions) (f : Connection → TmuxIO α) : TmuxIO α := do
  TmuxIO.ofExcept (← withPrivateServerReport opts f).result

/-- Parse a {lit}`TMUX` environment value ({lit}`<socket-path>,<pid>,<session>`) into an
{name}`Endpoint`, peeling the trailing two comma-separated fields from the right so socket paths
containing commas remain intact. Returns {lit}`none` for empty, malformed, or relative paths. -/
def Endpoint.parseTmuxEnv (value : String) : Option Endpoint :=
  let parts := value.splitOn ","
  if parts.length < 3 then none
  else
    let socket := String.intercalate "," (parts.dropLast.dropLast)
    if socket.startsWith "/" then some ⟨System.FilePath.mk socket⟩ else none

/-- Read the enclosing tmux server endpoint from the {lit}`TMUX` environment variable,
returning {lit}`none` when unset or invalid. -/
def Endpoint.fromEnv? : IO (Option Endpoint) := do
  match ← IO.getEnv "TMUX" with
  | some value => return Endpoint.parseTmuxEnv value
  | none => return none

/-- Compute tmux's default Unix socket path using {lit}`TMUX_TMPDIR` or {lit}`/tmp`. -/
def Endpoint.default? : IO (Option Endpoint) := do
  let out ← IO.Process.output { cmd := "id", args := #["-u"] }
  if out.exitCode != 0 then return none
  let uid := out.stdout.trimAscii.toString
  if uid.isEmpty then return none
  let tmp := (← IO.getEnv "TMUX_TMPDIR").filter (!·.isEmpty) |>.getD "/tmp"
  return some ⟨System.FilePath.mk tmp / s!"tmux-{uid}" / "default"⟩

/-- Opt-in connection to the server named by {lit}`TMUX`. Throws {name}`Error.absent` when
{lit}`TMUX` is unset or malformed. -/
def withCurrentServer (executable := "tmux") (request : RequestOptions := {})
    (pinPolicy : PinPolicy := .require) (f : Connection → TmuxIO α) : TmuxIO α := do
  let some endpoint ← TmuxIO.ofIO Endpoint.fromEnv? | throw .absent
  withConnection { endpoint, executable, request, pinPolicy } f

/-- Opt-in connection to tmux's default socket for the current user. Throws {name}`Error.absent`
when the default socket path cannot be determined or does not exist. -/
def withDefaultServer (executable := "tmux") (request : RequestOptions := {})
    (pinPolicy : PinPolicy := .require) (f : Connection → TmuxIO α) : TmuxIO α := do
  let some endpoint ← TmuxIO.ofIO Endpoint.default? | throw .absent
  withConnection { endpoint, executable, request, pinPolicy } f

end Tmux
