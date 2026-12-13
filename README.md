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

## Count active panes

Use Lean 4.36.0 and stable tmux 3.3a or later on Linux. Follow the
[setup instructions](.github/CONTRIBUTING.md#set-up-lean), then build
the package in a checkout.

```console
$ lake --wfail build
```

Run [the example](Examples/First.lean) under the
[Linux test supervisor](scripts/README.md#run-live-tests).

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/First.lean
```

### [`withPrivateServer`](Tmux/Internal/Engine.lean)

The callback receives a connection to a private server. The library stops
that server when the callback returns or fails.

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

After the supervisor identifies tmux, the program prints one line.

<!-- example Examples/First.expected -->
```text
1
```

### [`Connection.snapshot`](Tmux/Connection.lean)

The snapshot combines four server listings. Each
[`Selection.filter`](Tmux/Model.lean) reads the captured values locally.
A failed operation raises an IO error through [`TmuxIO.run`](Tmux/Error.lean).

## Update one shared pane

[Select a single pane](docs/architecture.md#select-one-pane) even when two
sessions share its window. Verify that a new read sees the title change
and handle the error after the pane disappears.

[Save and fetch a query](docs/queries.md) with
[`Query.panes`](Tmux/Query/Predicate.lean). Import `Tmux.Proofs` for the
[normalization theorem](Tmux/Proofs/Query.lean). You can also
[prove a selection is a singleton](docs/proofs.md) and check how a
title with an embedded newline survives decoding.

## Run a sequence of commands

[Split and send input](docs/commands.md) with
[`Connection.splitAndSend`](Tmux/Plan.lean). Keep the new pane's ID even
when sending text fails.

[Restore a layout](docs/layouts.md) with
[`Connection.applyLayout`](Tmux/WindowLayout.lean). Check the assignment
of pane IDs before restoring a saved layout.

## Watch pane output

[Observe a terminal echo](docs/control.md#observe-one-echo) with
[`Tmux.Control`](Tmux/Control.lean) on tmux 3.7 or newer. The same example
polls the screen on older supported releases.

## Support

- See the [compatibility guide](docs/compatibility.md) before borrowing
  a server. Its socket must support a hard link into a private directory.
- This [MIT-licensed](LICENSE) package is under development. Use an exact
  Git revision. Registry releases and a hosted reference are pending.
- Arbitrary FORMAT parsing and remote filtering are outside this package.
  See [Contributing](.github/CONTRIBUTING.md) to run the checks or make
  a change.
