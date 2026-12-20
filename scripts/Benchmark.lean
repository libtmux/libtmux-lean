import Tmux
import Tmux.Control

/-! Measure large snapshots, narrow queries, control-mode throughput and per-operation latency
on a private tmux server. Uses {lit}`LIBTMUX_TEST_TMUX` when set, falling back to {lit}`tmux`. -/

open Tmux

/-- Return the tmux executable configured for benchmarks. -/
private def tmuxBin : IO String := do
  let raw := ((← IO.getEnv "LIBTMUX_TEST_TMUX").getD "").trimAscii.toString
  return if raw.isEmpty then "tmux" else raw

/-- Populate a private server with 50+ panes across multiple sessions and windows. -/
private def buildFixture (c : Connection) : TmuxIO (SessionRef × PaneRef) := do
  let cat : Program := .program "/bin/cat" #["-u"]
  let snap0 ← c.snapshot
  let s0 ← c.oneSessionRef snap0.sessions
  let p0 ← c.onePaneRef snap0.panes
  let mut windows := #[]
  for i in [:4] do
    let w ← c.newWindow s0 { name := some s!"w{i}", command := cat }
    windows := windows.push w
  -- Split each of the 4 extra windows into 12 panes (48 + 1 initial = 49), plus 1 extra session.
  for w in windows do
    let mut anchor := w.pane
    for _ in [:11] do
      anchor ← c.splitPane anchor { command := cat }
      let _ ← c.selectLayout w.window .tiled
  let s1 ← c.createSession { name := "extra", command := cat }
  let _ ← c.splitPane s1.pane { command := cat }
  return (s0, p0)

/-- Measure average time per iteration across {lit}`iters` repetitions. -/
private def timedMs (iters : Nat) (action : TmuxIO Unit) : TmuxIO Nat := do
  let t0 ← IO.monoMsNow
  for _ in [:iters] do
    action
  let t1 ← IO.monoMsNow
  return t1 - t0

/-- Run all four benchmark workloads inside one isolated private server. -/
private def runBench (c : Connection) : TmuxIO Unit := do
  let (s0, p0) ← buildFixture c
  let large ← c.snapshot
  IO.println (s!"fixture panes={large.panes.size} windows={large.windows.size} " ++
    s!"sessions={large.sessions.size}")
  let snapMs ← timedMs 10 do discard c.snapshot
  IO.println s!"snapshot_50panes total_ms={snapMs} avg_ms={snapMs / 10} iters=10"
  let q := Query.panes (PanePred.active)
  let fullStart ← c.clientCount
  let fullMs ← timedMs 10 do discard (q.fetch c)
  let fullLaunches := (← c.clientCount) - fullStart
  let narrowStart ← c.clientCount
  let narrowMs ← timedMs 10 do discard (q.fetchRows c)
  let narrowLaunches := (← c.clientCount) - narrowStart
  IO.println s!"query_full total_ms={fullMs} avg_ms={fullMs / 10} launches={fullLaunches}"
  IO.println s!"query_narrow total_ms={narrowMs} avg_ms={narrowMs / 10} launches={narrowLaunches}"
  let connTitleMs ← timedMs 20 do c.setPaneTitle p0 "conn-bench"
  IO.println s!"op_connection_title total_ms={connTitleMs} avg_ms={connTitleMs / 20} iters=20"
  if c.supports .control then
    c.withControl s0 { delivery := .bytes } fun client => do
      let ctrlTitleMs ← timedMs 20 do discard (client.setPaneTitle p0 "ctrl-bench")
      IO.println s!"op_control_title total_ms={ctrlTitleMs} avg_ms={ctrlTitleMs / 20} iters=20"
      -- Measure sustained control-mode byte streaming with a deterministic shell payload.
      let totalBytes := 65536
      let payload := s!"head -c {totalBytes} /dev/zero | tr '\\0' 'A'; exec sleep 5"
      let target ← client.splitPane p0 { command := .shell payload }
      let t0 ← IO.monoMsNow
      let mut received := 0
      let deadline := t0 + 15000
      while received < totalBytes && (← IO.monoMsNow) < deadline do
        let left := Std.Time.Millisecond.Offset.ofNat (deadline - (← IO.monoMsNow))
        let chunk ← client.nextOutput { timeout := left }
        if chunk.pane == target.value.id then
          received := received + chunk.bytes.size
      let elapsed := max 1 ((← IO.monoMsNow) - t0)
      let kbps := (received * 1000) / (elapsed * 1024)
      IO.println s!"control_stream bytes={received} elapsed_ms={elapsed} kb_per_sec={kbps}"
      discard (client.killPane target.value)

/-- Entry point starting a single isolated server for benchmarking. -/
def main : IO Unit := do
  let exe ← tmuxBin
  TmuxIO.run <| withPrivateServer {
    executable := exe
    command := .program "/bin/cat" #["-u"]
  } runBench
