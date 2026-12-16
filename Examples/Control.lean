import Tmux
import Tmux.Control

/-! Observe one echo on a private server, with an explicit polling fallback. -/

open Tmux

/-- Read only the chosen pane. A single write can produce several chunks. -/
private def echo (client : Control .bytes) (pane : PaneRef) : TmuxIO Unit := do
  let expected := "ready".toUTF8
  let untilMs := (← IO.monoMsNow) + 5000
  let _ ← client.sendText pane "ready"
  let mut seen := ByteArray.empty
  while seen.size < expected.size do
    let chunk ← client.nextOutput { timeoutMs := untilMs - (← IO.monoMsNow) }
    if chunk.pane == pane.id then seen := seen ++ chunk.bytes
  unless seen == expected do throw (.protocol "unexpected echo")

/-- Check the echo before printing the result. The scope owns both clients. -/
def main : IO Unit := do
  TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun c => do
    let graph ← c.snapshot
    let p ← TmuxIO.ofExcept (graph.panes.one.mapError Error.selection)
    let pane ← c.paneRef graph p.id
    if c.supports .control then
      let s ← TmuxIO.ofExcept (graph.sessions.one.mapError Error.selection)
      let session ← c.sessionRef graph s.id
      c.withControl session { delivery := .bytes } fun client => do
        echo client pane
    else
      c.sendText pane "ready"
      discard <| c.waitForText pane "ready"
  IO.println "ready"
