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

Set up [Lean 4.36.0](.github/CONTRIBUTING.md#set-up-lean) and Git. For live
automation on Linux, install stable tmux 3.3a or later and make sure `tmux`
is on `PATH`. You can also [select recorded panes](docs/offline.md) without
installing tmux.

Create an executable project with Lean 4.36.0 active.

```console
$ lake new downstream exe
```

```console
$ cd downstream
```

Append this dependency to the [`lakefile.toml`][package] in `downstream`.
It pins a tested revision of the library while development continues.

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

## Count active panes

Use the [example for `Main.lean`](Examples/First.lean) in place of the
starter program.
[`withPrivateServer`](Tmux/Internal/Engine.lean) starts one private daemon
and runs `cat` in its initial pane. The library stops that daemon when the
callback returns or fails. Existing sessions stay separate.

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

Build and run the executable from `downstream`.

```console
$ lake --wfail build
```

```console
$ .lake/build/bin/downstream
```

The only pane in the new window is active. The program prints its count.

<!-- example Examples/First.expected -->
```text
1
```

[`Connection.snapshot`](Tmux/Connection.lean) combines four server
listings. Each
[`Selection.filter`](Tmux/Model.lean) reads the captured values locally.
A failed operation raises an IO error through [`TmuxIO.run`](Tmux/Error.lean).

If the initial command fails, check `tmux -V` and the
[daemon requirements](docs/compatibility.md#check-the-daemon-before-dispatch).
For a running server, [borrow an explicit socket](docs/projections.md).
From a library checkout, use the [test supervisor](scripts/README.md#run-live-tests)
to run the examples and detect leaked processes.

## Update one shared pane

[Select a single pane](docs/architecture.md#select-one-pane) even when two
sessions share its window. Verify that a new read sees the title change
and handle the error after the pane disappears.

[Save and fetch a query](docs/queries.md) with
[`Query.panes`](Tmux/Query/Predicate.lean). Import
[`Tmux.Proofs`](Tmux/Proofs.lean) for the
[`Selection.matching_normalize`](Tmux/Proofs/Query.lean) theorem. You can also
[prove a selection is a singleton](docs/proofs.md) and check how a
title with an embedded newline survives decoding.

## Run a sequence of commands

[Split and send input](docs/commands.md) with
[`Connection.splitAndSend`](Tmux/Plan.lean). Keep the new pane's ID even
when sending text fails. [Cancel a request](docs/cancel.md) and distinguish
an interrupted reply from a command that never ran.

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
  Git revision. You can [build the reference](docs/libtmux.org.md)
  locally while hosting and registry publication are pending.
- Arbitrary FORMAT parsing and remote filtering are outside this package.
  See [Contributing](.github/CONTRIBUTING.md) to run the checks or make
  a change.

[package]: https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/#--tech-term-package-configuration
[toolchain]: https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Managing-Toolchains-with-Elan/#--tech-term-toolchain-file
[manifest]: https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/#--tech-term-manifest
