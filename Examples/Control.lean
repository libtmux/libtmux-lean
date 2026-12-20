import Tmux
import Tmux.Control

/-! Observe one echo on a private server, with an explicit polling fallback. -/

open Tmux

/-- Check the echo before printing the result. The scope owns both clients. -/
def main : IO Unit := do
  TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun c => do
    let graph ← c.snapshot
    let pane ← c.onePaneRef graph.panes
    if c.supports .control then
      let session ← c.oneSessionRef graph.sessions
      c.withControl session { delivery := .bytes } fun client => do
        let expected := "ready".toUTF8
        let untilMs := (← IO.monoMsNow) + 5000
        let _ ← client.sendText pane "ready"
        let mut seen := ByteArray.empty
        while seen.size < expected.size do
          let ms := untilMs - (← IO.monoMsNow)
          let left := Std.Time.Millisecond.Offset.ofNat ms
          let chunk ← client.nextOutput { timeout := left }
          if chunk.pane == pane.id then seen := seen ++ chunk.bytes
        unless seen == expected do throw (.protocol "unexpected echo")
    else
      c.sendText pane "ready"
      discard <| c.waitForText pane "ready"
  IO.println "ready"
