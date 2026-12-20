module

public import Tmux.Operations
import all Tmux.Scope

/-! Named paste buffers. Check abort cleanup before creating any intermediate state. -/

public section
namespace Tmux.Connection
open Internal

/-- Reject empty names and NUL before entering tmux's shared paste buffer namespace. -/
private def bufferName (name : String) : TmuxIO Unit := do
  if name.isEmpty || name.contains '\x00' then throw (.invalid "invalid buffer name")

/-- Keep option-like content after the argument terminator so the payload stays literal. -/
private def writeBuffer (name content : String) :=
  #["set-buffer", "-b", name, "--", content]

/-- Name both the destination and the buffer, with optional deletion after a successful paste. -/
private def paste (id : PaneId) (name : String) (deleteAfter : Bool) :=
  #["paste-buffer", "-t", id.render, "-b", name] ++ (if deleteAfter then #["-d"] else #[])

/-- Store nonempty text in a named buffer, overwriting any previous contents.
An empty string raises {name}`Error.invalid` before dispatch. On tmux 3.7 and later,
a backslash in the name raises {name}`Error.unsupported` because tmux would store
a different name. Use {lit}`deleteBuffer` to remove a buffer on tmux 3.4 or newer. -/
def setBuffer (c : Connection) (name content : String) (options : RequestOptions := {}) :
    TmuxIO Unit := do
  let b ← budget options
  bufferName name
  let _ ← execute c b #[writeBuffer name content] true

/-- Delete exactly this name. Requires 3.4 even when the buffer was previously seen. -/
def deleteBuffer (c : Connection) (name : String) (options : RequestOptions := {}) :
    TmuxIO Unit := do
  let b ← budget options
  bufferName name
  let _ ← execute c b #[#["delete-buffer", "-b", name]] true

/-- Rename exactly this buffer without falling back to the top buffer. Requires 3.4.
Use the observed source name verbatim. As with {name}`setBuffer`, tmux 3.7 and later
cannot preserve a backslash in the destination name. -/
def renameBuffer (c : Connection) (name newName : String) (options : RequestOptions := {}) :
    TmuxIO Unit := do
  let b ← budget options
  bufferName name
  bufferName newName
  let _ ← execute c b #[#["set-buffer", "-b", name, "-n", newName]] true

/-- Paste an existing named buffer. Native paste-and-delete is available even on 3.3a. -/
def pasteBuffer (c : Connection) (target : PaneRef) (name : String) (deleteAfter := false)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  checkRef c target
  bufferName name
  let _ ← execute c b #[paste target.id name deleteAfter] true (some target.id.render)

/--
Check every stage before creating a unique temporary buffer and retain cleanup failures even if the
creation reply is lost.
-/
private def staged (c : Connection) (b : Budget) (target : PaneRef) (content : String)
    (cleanup : IO.Ref (Array String)) : TmuxIO Unit := do
  checkRef c target
  let name := s!"libtmux-{← IO.rand 0 0xffffffffffffffff}-{← IO.rand 0 0xffffffffffffffff}"
  let create := writeBuffer name content
  let use := paste target.id name false
  let remove := #["delete-buffer", "-b", name]
  for item in #[create, use, remove] do
    let _ ← TmuxIO.ofExcept (Native.prepare c.daemon.version item)
  let result ← (execute c b #[create] true).toBaseIO
  if let .error e := result then
    let mayExist := match e with
      | .cancelled f | .deadline f | .overflow f => f.uncertain
      | .uncertain .. | .cleanup .. => true
      | _ => false
    unless mayExist do throw e
  try
    let _ ← TmuxIO.ofExcept result
    let _ ← execute c b #[use] true (some target.id.render)
  finally
    let task ← BaseIO.asTask (do
      let finish ← budget { timeoutMs := 1500 }
      if let .error e ← (execute c finish #[remove] true).toBaseIO then
        cleanup.modify (·.push s!"remove {name}: {e}")) .dedicated
    let _ ← IO.wait task

/-- Paste a temporary text buffer. Preserve the paste result and any separate
cleanup failure. Empty text raises {name}`Error.invalid` before staging. The name uses
a random suffix. Requires safe deletion on 3.4+. -/
def pasteTextReport (c : Connection) (target : PaneRef) (content : String)
    (options : RequestOptions := {}) : BaseIO (ScopeReport Unit) := do
  let b ← budget options
  let cleanup ← IO.mkRef #[]
  let body ← (serialized c b (staged c b target content cleanup)).toBaseIO
  return ⟨body, ← cleanup.get⟩

/-- Paste nonempty text through a temporary named buffer, with bounded cleanup after dispatch.
See {name}`pasteTextReport` for separate body and cleanup results. -/
def pasteText (c : Connection) (target : PaneRef) (content : String)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  TmuxIO.ofExcept (← c.pasteTextReport target content options).result

/-- Load a file into a named buffer (or the default stack if {lit}`name` is {name}`Option.none`).
Hashes in {lit}`path` stay literal. On tmux 3.7 and later, a backslash in {lit}`name` raises
{name}`Error.unsupported` because tmux would store an escaped buffer name. -/
def loadBuffer (c : Connection) (path : String) (name : Option String := none)
    (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  if path.isEmpty || path.contains '\x00' then throw (.invalid "invalid buffer file path")
  let mut args := #["load-buffer"]
  if let some n := name then
    bufferName n
    args := args ++ #["-b", n]
  let _ ← execute c b #[args ++ #["--", literalFormat path]] true

/-- Save a named buffer (or top buffer if {lit}`name` is {name}`Option.none`) to {lit}`path`.
Hashes in {lit}`path` stay literal. -/
def saveBuffer (c : Connection) (path : String) (name : Option String := none)
    (append := false) (options : RequestOptions := {}) : TmuxIO Unit := do
  let b ← budget options
  if path.isEmpty || path.contains '\x00' then throw (.invalid "invalid buffer file path")
  let mut args := #["save-buffer"]
  if append then args := args.push "-a"
  if let some n := name then
    bufferName n
    args := args ++ #["-b", n]
  let _ ← execute c b #[args ++ #["--", literalFormat path]] true

end Tmux.Connection
