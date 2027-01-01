<!-- libtmux-logo -->
<div align="center">
  <picture>
    <source srcset="assets/logo.svg" type="image/svg+xml">
    <img src="assets/logo-512.png" width="128" height="128" alt="libtmux for Lean">
  </picture>
</div>
<!-- /libtmux-logo -->

<h1 align="center">libtmux for Lean</h1>

[![Lean](https://github.com/libtmux/libtmux-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/libtmux/libtmux-lean/actions/workflows/ci.yml)
[![License MIT](https://img.shields.io/badge/license-MIT-blue)](LICENSE)

Typed tmux automation for Lean 4 on Unix (`Linux` and `macOS`), supporting
tmux **3.3a or newer** and [offline snapshot work](docs/offline.md) without
tmux. The [Lake package](lakefile.toml) is `libtmux`: import `Tmux` for live
control and `Tmux.Pure` for pure models.

## Quick recipes

Each recipe uses [`withPrivateServer`](Tmux/Scope.lean) to run an
isolated tmux daemon and stop it on exit, leaving existing sessions untouched.

### Count active panes in a fresh session

Read one immutable [`Snapshot`](Tmux/Model.lean) and filter active panes
locally without launching another tmux client:

<!-- example Examples/First.lean -->
```lean
import Tmux

/-! Select active panes from one immutable observation. -/

open Tmux

/-- Prints the number of active panes in one fresh private server. -/
def main : IO Unit := do
  let count ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun connection => do
    let snapshot ← connection.snapshot
    return (snapshot.panes.filter (·.active)).size
  IO.println count
```

<!-- example Examples/First.expected -->
```text
1
```

### Split a pane, send input and label panes

Resolve a singleton pane with
[`Connection.onePaneRef`](Tmux/Scope.lean), pass `Percent.ofNat 40`,
run a dependent [`Plan`](Tmux/Plan.lean), wait for output and update both
panes with [`Connection.applyTo`](Tmux/Plan.lean):

<!-- example Examples/Commands.lean -->
```lean
import Tmux

/-! Send input after a split, then label both panes in a batch. -/

open Tmux

/-- Keep the new pane ID if a later step fails. -/
private def send (c : Connection) : TmuxIO PaneId := do
  let start ← c.onePaneRef (← c.snapshot).panes
  let split : SplitOptions := {
    placement := .right
    size := .percent (Percent.ofNat 40)
    command := .program "/bin/cat" #["-u"]
  }
  let plan : Plan := ⟨start, #[.split split, .text "-status;", .keys #[.enter]]⟩
  let report ← plan.run c
  if let some e := report.failure? then
    if report.current.id != start.id then
      TmuxIO.ofIO (IO.eprintln s!"Created {report.current.id} before failure")
    throw e
  let _ ← c.waitForText report.current "-status;\n-status;"
  return report.current.id

/-- Check each attempted target and read the two titles back from tmux. -/
private def labelBoth (c : Connection) : TmuxIO Nat := do
  let rows := (← c.snapshot).panes
  let reports ← c.applyTo rows #[.title "ready"]
  for report in reports do
    if let some e := report.failure? then throw e
  let after ← c.snapshot
  unless reports.size == 2 && after.panes.size == 2 &&
      after.panes.all (·.title == "ready") do
    throw (.protocol "expected two labeled panes")
  return reports.size

/-- Report the echoed input and batch size after the server stops. -/
def main : IO Unit := do
  let (pane, count) ← TmuxIO.run <| withPrivateServer {
    width := 180, command := .program "/bin/cat" #["-u"]
  } fun c => do
    let pane ← send c
    return (pane, ← labelBoth c)
  IO.println s!"Echo observed in {pane}"
  IO.println s!"Labeled {count} panes"
```

<!-- example Examples/Commands.expected -->
```text
Echo observed in %1
Labeled 2 panes
```

If sending fails after the split,
[keep the created pane ID](docs/commands.md#keep-the-successful-part).

### Query panes and update a title

Save a [`Query.panes`](Tmux/Query/Predicate.lean) request, resolve one
matching pane with [`onePaneRef`](Tmux/Scope.lean), change its title
and read the updated row back via `oneIO`:

<!-- example Examples/Query.lean -->
```lean
import Tmux

/-! Reuse a checked request and compare two independent observations. -/

open Tmux

/-- Checks the effect of a title change with a second fetch. -/
private def labelFromQuery (c : Connection) (request : Query Pane) :
    TmuxIO String := do
  let rows ← request.fetch c
  let target ← c.onePaneRef rows
  c.setPaneTitle target "wide"
  let current ← (← request.fetch c).oneIO
  return current.title

/-- Runs the same saved request twice on a private server. -/
def main : IO Unit := do
  let wide := PanePred.widthAtLeast 100
  let request := Query.panes (PanePred.active.and wide)
  let saved ← IO.ofExcept request.encode
  let query ← IO.ofExcept (Query.decodePanes saved)
  let title ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun c => labelFromQuery c query
  IO.println title
```

<!-- example Examples/Query.expected -->
```text
wide
```

[Compare local filters with typed fetches](docs/queries.md#fetch-and-act) across
sessions, windows, panes and attached clients.

## Stream live control output

Check [`Connection.supports`](Tmux/Operations.lean) and attach a typed control
client on tmux 3.3a or later with
[`Control.Delivery.bytes`](Tmux/Control/Channel.lean) (or `.events` /
`.snapshots`), falling back to polling when needed:

<!-- example Examples/Control.lean -->
```lean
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
```

<!-- example Examples/Control.expected -->
```text
ready
```

[Choose a control delivery mode](docs/control.md#choose-one-reader) for events,
snapshots without subprocesses or ordered pane bytes.

See the [tmux CLI cheat sheet](docs/cheatsheet.md) for a task lookup table and
a runnable workspace example.

## Capabilities and design

| Area | Highlight |
| --- | --- |
| Refs and lifecycle | `onePaneRef`, `oneWindowRef`, `oneSessionRef`, `oneLinkRef`, `Selection.oneIO`, `CreatedSession`, `CreatedWindow`, `ensureSession`, `ensureWindow`, `Percent.ofNat` |
| Shared transport | `TmuxClient` runs `Command` values over `Connection` (`Id`) and `Control` (`Control.Receipt`) |
| Command coverage | Sessions, windows, panes, layouts, buffers, keys, hooks, options, env, popups (`client`, `closeExisting`), `pipe-pane`, `waitFor`, `rawGroup`, `rawUnchecked` |
| Program runs | `runProgram`, `startProgram` and `withProgram` start an argument vector in its own pane and return its exit status or signal and a bounded copy of its output (tmux 3.7 or newer) |
| Typed edges | `OptionKey : Type → Type`, `UnsupportedFeature` on `Error.unsupported`, `Control.Notification`, `Std.Time.Millisecond.Offset` timeouts |
| Typed queries | Unified `Pred α` over `sessions`, `windows`, `panes` and `clients` with v1 JSON codecs, `O(1)` ID indexes and deduplicated narrow `queryRows` |
| Amortized cost | Single-launch compound snapshots, local pin revalidation, `ByteArray` protocol decoders and in-process `Control.snapshot` |
| Control streams | Compile-time `Delivery`-indexed readers and monotonic-epoch `Gate` (1 to 5 ms bounded sleep backoff avoiding Lean 4.37 libuv exit-139 races) across tmux 3.3a+ |
| Unix portability | `PATH`-resolved `kill`, pure-Lean pin checks, macOS/Linux socket limits, `0700` sibling pin dirs, `PinPolicy`, opt-in `Endpoint` discovery |
| Formal proofs | Optional `Tmux.Proofs` (standard axioms only) covering protocol codecs, snapshots, selection, query normalization and `Layout.parse` |

## Install from Git

Use [Lean 4.37.1](.github/CONTRIBUTING.md#set-up-lean) and Git. For live
automation on Unix, install stable tmux 3.3a or later on `PATH`.

```console
$ lake new downstream exe
$ cd downstream
```

Append this dependency to [`lakefile.toml`][package]. The four programs above
compile against this revision:

```toml
[[require]]
name = "libtmux"
git = "https://github.com/libtmux/libtmux-lean.git"
rev = "c87953ebf9fbdef88b7bf8ff3e1987c5447e7ec8"
```

### Run an example

Replace [`Main.lean`][main] with any recipe above, then build and run:

```console
$ lake --wfail update
$ lake --wfail build
$ .lake/build/bin/downstream
```

Commit your project's [`lean-toolchain`][toolchain] and
[`lake-manifest.json`][manifest] for reproducible builds. If startup fails,
check `tmux -V` and the
[daemon requirements](docs/compatibility.md#check-the-daemon-before-dispatch).
To use a running server, [borrow an explicit socket](docs/projections.md).

## Explore the library

- [Select shared panes](docs/architecture.md#select-one-pane) and distinguish
  physical identities from window links.
- [Handle cancellation and failure](docs/cancel.md) with `CancelToken` and
  `ScopeReport`.
- [Restore window layouts](docs/layouts.md) safely across tmux versions.
- Import [`Tmux.Proofs`](Tmux/Proofs.lean) to
  [consume formal guarantees](docs/proofs.md).
- [Run live checks in a checkout](scripts/README.md#run-live-tests) and audit
  for leaked processes.

## Support

- Read release notes in the [changelog](CHANGELOG.md).
- Check [compatibility](docs/compatibility.md) before borrowing a server: the
  library tries a private `0700` sibling pin directory first, then `TMPDIR` or
  direct probing under `PinPolicy.fallbackDirect`.
- Build the API reference locally from [the site guide](docs/libtmux.org.md).
- This [MIT-licensed](LICENSE) package has no external Lean dependencies. See
  [Contributing](.github/CONTRIBUTING.md) before submitting a change.

[main]: https://github.com/leanprover/lean4/blob/v4.37.1/src/lake/Lake/CLI/Init.lean#L50-L53
[package]: https://lean-lang.org/doc/reference/4.37.1/Build-Tools-and-Distribution/Lake/#--tech-term-package-configuration
[toolchain]: https://lean-lang.org/doc/reference/4.37.1/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/#--tech-term-toolchain-file
[manifest]: https://lean-lang.org/doc/reference/4.37.1/Build-Tools-and-Distribution/Lake/#--tech-term-manifest
