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
The [Lake package](lakefile.toml) is `libtmux`. Import `Tmux` for live operations
or `Tmux.Pure` for offline work.

## Count active panes

Use Lean 4.36.0 and stable tmux 3.3a or later on Linux. From a checkout,
build the library and run [the example](Examples/First.lean).

```console
$ lake build
```

```console
$ lean --run scripts/Live.lean -- lake env lean --run Examples/First.lean
```

```lean
import Tmux

open Tmux

/-- Print the number of active panes in one fresh private server. -/
def main : IO Unit := do
  let count ← TmuxIO.run <| withPrivateServer {
    command := .program "/bin/cat" #["-u"]
  } fun connection => do
    let snapshot ← connection.snapshot
    return (snapshot.panes.filter (·.active)).size
  IO.println count
```

[`withPrivateServer`](Tmux/Internal/Engine.lean) starts one private daemon.
[`snapshot`](Tmux/Connection.lean) reads the server. Filtering runs locally.
The program prints `1` after cleanup. A failed operation raises an IO error.

[Update a linked pane](Examples/Linked.lean) shows how to require exactly
one match, set its title once and handle a stale target.

[Save and fetch a query](docs/queries.md) explains how typed predicates
select captured rows and retain a snapshot for later target resolution.
Import `Tmux.Proofs` for the local normalization theorem.

[Split and send input](docs/commands.md) covers literal text, explicit keys,
pane waits, sparse hooks and partial plan failures.

[Restore a layout](docs/layouts.md) checks live pane assignments and keeps
floating placement separate from modal state.

## Support

This source package is under development. Borrowing an existing server
requires an explicit socket that can be hard-linked into a private temporary
directory. See [Contributing](.github/CONTRIBUTING.md) for tests and setup.
