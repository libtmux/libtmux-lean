import Tmux
import Tmux.Control

/-! Compare six lines on one idle graph using four scheduling strategies. Run through
[Live.lean](Live.lean) for private sockets and independent process cleanup checks.
The recorded times describe this run only. They are unsuitable as benchmark scores. -/

open Tmux

/-- Use the same native column order for each subprocess strategy. -/
private def sessions := #["list-sessions", "-F", "#{session_id}"]

/-- Windows in the fixture each have exactly one link. -/
private def windows := #["list-windows", "-a", "-F", "#{window_id}"]

/-- The different widths make a reordered result visible. -/
private def panes := #["list-panes", "-a", "-F", "#{pane_id}:#{pane_width}"]

/-- The expected bytes come from fixture construction, independently of any listing. -/
private def expected := "$0\n$1\n@0\n@1\n%0:180\n%1:80\n".toUTF8

/-- Collects one command at a time in the stated order. -/
private def serial (c : Connection) : TmuxIO ByteArray := do
  let a ← c.raw sessions
  let b ← c.raw windows
  let d ← c.raw panes
  return a.stdout ++ b.stdout ++ d.stdout

/-- Join all three operations before inspecting the first error, even when one client fails. -/
private def parallel (c a b : Connection) : TmuxIO ByteArray := do
  let x ← BaseIO.asTask (c.raw sessions).toBaseIO .dedicated
  let y ← BaseIO.asTask (a.raw windows).toBaseIO .dedicated
  let z ← BaseIO.asTask (b.raw panes).toBaseIO .dedicated
  let first ← IO.wait x
  let second ← IO.wait y
  let third ← IO.wait z
  return (← TmuxIO.ofExcept first).stdout ++ (← TmuxIO.ofExcept second).stdout ++
    (← TmuxIO.ofExcept third).stdout

/-- A single group gets one exit status. The library preflights all three commands together. -/
private def grouped (c : Connection) : TmuxIO ByteArray := do
  Internal.execute c (← Internal.budget {}) #[sessions, windows, panes] false

/-- Reconstruct the same six lines from three independently guarded replies. -/
private def warm (client : Control) : TmuxIO ByteArray := do
  let a ← client.listSessions
  let b ← client.listWindows
  let d ← client.listPanes
  unless a.guard.number < b.guard.number && b.guard.number < d.guard.number do
    throw (.protocol "control command numbers out of order")
  let rows := a.value.map toString ++ b.value.map toString ++
    d.value.map fun (id, width) => s!"{id}:{width}"
  return (String.join (rows.toList.map (· ++ "\n"))).toUTF8

/-- Sum the port's client launch counters, including qualification probes. -/
private def launches (connections : Array Connection) : BaseIO Nat := do
  let mut total := 0
  for c in connections do total := total + (← c.clientCount)
  return total

/-- An independent observation outside the timed listing detects leftover control clients. -/
private def attachments (c : Connection) (expectedCount : Nat) : TmuxIO Unit := do
  let clients ← c.project Tmux.Format.clients
  unless clients.size == expectedCount do
    throw (.observation s!"found {clients.size} attached clients, expected {expectedCount}")

/--
Track setup, the timed listing and the start of scope cleanup independently. Timing excludes
the two explicit client-count checks. The caller prints teardown after the scopes have closed.
-/
private def sample (name : String) (start setupClients active expectedLaunches : Nat)
    (c : Connection) (others : Array Connection) (work : TmuxIO ByteArray) : TmuxIO Nat := do
  let ready ← IO.monoNanosNow
  attachments c active
  let connections := #[c] ++ others
  let before ← launches connections
  let t ← IO.monoNanosNow
  let bytes ← work.toBaseIO
  let elapsed := (← IO.monoNanosNow) - t
  let count := (← launches connections) - before
  let row := s!"mode={name} setupNs={ready - start} setupClients={setupClients} " ++
    s!"attached={active} listingNs={elapsed} processes={count}"
  match bytes with
  | .error e =>
    TmuxIO.ofIO (IO.println s!"{row} error={e}")
    throw e
  | .ok output =>
    TmuxIO.ofIO (IO.println s!"{row} error=none result={repr (String.fromUTF8? output)}")
    unless count == expectedLaunches && output == expected do
      throw (.observation s!"unexpected process count or ordered listing in {name}")
    IO.monoNanosNow

/-- A successful scope exit must leave a fresh observer with no attached clients. -/
private def cleaned (name : String) (c : Connection) (since : Nat) : TmuxIO Unit := do
  let elapsed := (← IO.monoNanosNow) - since
  attachments c 0
  TmuxIO.ofIO (IO.println s!"mode={name} cleanupNs={elapsed} remaining=0")

/-- Observe explicit attach refusal below the control boundary without ever launching a client. -/
private def measureControl (c : Connection) (session : SessionRef) : TmuxIO Unit := do
  let before ← c.clientCount
  let t ← IO.monoNanosNow
  let report ← c.withControlReport session {} fun client => do
    sample "control" t ((← c.clientCount) - before) 1 0 c #[] (warm client)
  if c.supports .control then
    let done ← TmuxIO.ofExcept report.result
    unless report.exitCode == some 0 && report.stderr.isEmpty do
      throw (.protocol "control client failed after listing")
    cleaned "control" c done
  else
    let .error (.unsupported "control-mode" _) := report.body
      | throw (.protocol "expected a pre-attachment refusal")
    unless (← c.clientCount) == before && report.exitCode.isNone do
      throw (.protocol "unexpected attachment on an unsupported server")
    attachments c 0
    TmuxIO.ofIO (IO.println "mode=control error=unsupported processes=0 attached=0 remaining=0")

/-- Compare one fixture with two sessions and two windows that remain unchanged throughout. -/
private def compareListings (c : Connection) : TmuxIO Unit := do
  let s ← c.snapshot
  let a ← TmuxIO.ofExcept (s.sessions.one.mapError Error.selection)
  let session ← c.sessionRef s a.id
  let _ ← c.createSession { name := "b", width := 80, command := .program "/bin/cat" #["-u"] }
  let done ← sample "serial" (← IO.monoNanosNow) 0 0 6 c #[] (serial c)
  cleaned "serial" c done
  let start ← IO.monoNanosNow
  let opts : ConnectOptions := { endpoint := c.endpoint }
  let done ← withConnection opts fun second => withConnection opts fun third => do
    let clients ← launches #[second, third]
    sample "parallel" start clients 0 6 c #[second, third] (parallel c second third)
  cleaned "parallel" c done
  let done ← sample "group" (← IO.monoNanosNow) 0 0 2 c #[] (grouped c)
  cleaned "group" c done
  measureControl c session

/-- Use a private foreground server. Failed comparisons and failed teardown both fail the run. -/
def main : IO Unit := do
  let start ← IO.monoNanosNow
  let done ← TmuxIO.run <| withPrivateServer {
      initialSession := "a", width := 180, command := .program "/bin/cat" #["-u"]
    } fun c => do
      let setup := (← IO.monoNanosNow) - start
      TmuxIO.ofIO (IO.println s!"fixture={c.daemon.version} setupNs={setup}")
      compareListings c
      IO.monoNanosNow
  IO.println s!"fixture cleanupNs={(← IO.monoNanosNow) - done}"
