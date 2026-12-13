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

Use Lean to select panes in a tmux snapshot and run commands against their IDs.
The [Lake package](lakefile.toml) is `libtmux`. Import `Tmux` for live
operations or `Tmux.Pure` for offline work.

## Install from Git

Use [Lean 4.36.0](.github/CONTRIBUTING.md#set-up-lean) and Git. For live
automation on Linux, install stable tmux 3.3a or later on `PATH`.
You can also [select recorded panes](docs/offline.md) without tmux.

Create a Lake project with the pinned Lean toolchain.

```console
$ lake new downstream exe
```

```console
$ cd downstream
```

Append this dependency to the [`lakefile.toml`][package] in `downstream`.
The four programs below use the public API at this revision.

```toml
[[require]]
name = "libtmux"
git = "https://github.com/libtmux/libtmux-lean.git"
rev = "9b91c6d20471f72d99e8a028f59bd9ffcd269249"
```

Run the following command to resolve the revision. Commit your project's
[`lean-toolchain`][toolchain] and [`lake-manifest.json`][manifest] so
another checkout can reproduce the build.

```console
$ lake --wfail update
```

## Run an example

Replace the contents of [`Main.lean`][main] in `downstream` with one program
below. Build and run it from that directory. Repeat these two commands
when you switch programs.

```console
$ lake --wfail build
```

```console
$ .lake/build/bin/downstream
```

Each program uses [`withPrivateServer`](Tmux/Internal/Engine.lean) to start
a private tmux server with `/bin/cat`. The library stops the server on
success or failure. Existing sessions stay separate.

If startup fails, check `tmux -V` and the
[daemon requirements](docs/compatibility.md#check-the-daemon-before-dispatch).
To use a running server, [borrow an explicit socket](docs/projections.md).

## [`Selection.filter`](Tmux/Model.lean) selects active panes

[`Connection.snapshot`](Tmux/Connection.lean) collects four listings.
[Count the active panes](Examples/First.lean) without contacting tmux again.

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

The new window has one pane. See
[how to select a single pane](docs/architecture.md#select-one-pane)
when two sessions share its window.

## [`Query.fetch`](Tmux/Connection.lean) reads back a new title

[Save a request](Examples/Query.lean) for active panes at least 100 cells wide.
Fetch once to choose a pane, then fetch again to read its new title.

<!-- example Examples/Query.lean -->
```lean
import Tmux

/-! Reuse a checked request and compare two independent observations. -/

open Tmux

/-- Checks the effect of a title change with a second fetch. -/
private def labelFromQuery (c : Connection) (request : Query Pane) :
    TmuxIO String := do
  let rows ← request.fetch c
  let pane ← TmuxIO.ofExcept (rows.one.mapError Error.selection)
  let target ← c.paneRef rows.snapshot pane.id
  c.setPaneTitle target "wide"
  let after ← request.fetch c
  let current ← TmuxIO.ofExcept (after.one.mapError Error.selection)
  return current.title

/-- Runs the same saved request twice on a private server. -/
def main : IO Unit := do
  let wide := PanePred.natAtLeast .width 100
  let request := Query.panes (.both (.boolIs .active true) wide)
  let saved ← IO.ofExcept request.encode
  let query ← IO.ofExcept (Query.decode saved)
  let title ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun c => labelFromQuery c query
  IO.println title
```

<!-- example Examples/Query.expected -->
```text
wide
```

[Compare a local filter with a fresh fetch](docs/queries.md#fetch-and-act).
If a pane disappears,
[handle the selection error](docs/architecture.md#choose-a-cardinality-rule).

## [`Plan.run`](Tmux/Plan.lean) splits a pane and sends input

[Send text and Enter](Examples/Commands.lean) to the new pane. Label both
panes with [`Connection.applyTo`](Tmux/Plan.lean) and check the results
against a fresh snapshot.

<!-- example Examples/Commands.lean -->
```lean
import Tmux

/-! Send input after a split, then label both panes in a batch. -/

open Tmux

/-- Keep the new pane ID if a later step fails. -/
private def send (c : Connection) : TmuxIO PaneId := do
  let before ← c.snapshot
  let row ← TmuxIO.ofExcept (before.panes.one.mapError Error.selection)
  let start ← c.paneRef before row.id
  let split : SplitOptions := {
    placement := .right
    size := .percent (Percent.ofNat 40 (by decide))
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

If the send fails after the split,
[keep the new pane ID](docs/commands.md#keep-the-successful-part).
[Check the outcome](docs/cancel.md) before repeating an interrupted command.

## [`Connection.withControl`](Tmux/Control.lean) watches an echo

The [echo program](Examples/Control.lean) reads pane bytes on tmux 3.7 or
newer. On earlier supported releases,
[`Connection.waitForText`](Tmux/Capture.lean) polls the screen.

<!-- example Examples/Control.lean -->
```lean
import Tmux
import Tmux.Control

/-! Observe one echo on a private server, with an explicit polling fallback. -/

open Tmux

/-- Read only the chosen pane. A single write can produce several chunks. -/
private def echo (client : Control) (pane : PaneRef) : TmuxIO Unit := do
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
```

<!-- example Examples/Control.expected -->
```text
ready
```

[Choose a reader](docs/control.md#choose-one-reader) for events, snapshots
or ordered pane bytes.

## Explore the library

- Import [`Tmux.Proofs`](Tmux/Proofs.lean) to
  [prove a selection is a singleton](docs/proofs.md) or check
  [`Selection.matching_normalize`](Tmux/Proofs/Query.lean).
- [Restore a layout](docs/layouts.md) after checking the saved pane IDs.
- [Run the examples in a checkout](scripts/README.md#run-live-tests) and
  check for leaked processes.

## Support

- Find new features and fixes in the [changelog](CHANGELOG.md).
- See the [compatibility guide](docs/compatibility.md) before borrowing
  a server. Its socket must support a hard link into a private directory.
- This [MIT-licensed](LICENSE) package is under development. Use an exact
  Git revision. You can [build the reference](docs/libtmux.org.md)
  locally while hosting and registry publication are pending.
- Arbitrary FORMAT parsing and remote filtering are outside this package.
  See [Contributing](.github/CONTRIBUTING.md) to run the checks or make
  a change.

[main]: https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Init.lean#L50-L53
[package]: https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/#--tech-term-package-configuration
[toolchain]: https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/#--tech-term-toolchain-file
[manifest]: https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/#--tech-term-manifest
