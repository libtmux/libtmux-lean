# Contributing

Build the `libtmux` package with Lean and its bundled build tool, Lake.
The default target builds `Tmux`. The offline suite exercises `Tmux.Pure`.
Live tests use Linux, stable tmux 3.3a or later, `cc`, Linux headers,
GNU coreutils and `which`. The scripts under [`scripts/`](../scripts)
run separately from the Lake library.

## Set up Lean

With [Elan](https://lean-lang.org/install/), run commands from the repository
root. Elan reads [`lean-toolchain`](../lean-toolchain) and installs that
release on first use.

```console
$ lake env lean --version
```

If you use [mise](https://mise.jdx.dev/), install the same release from
[`.tool-versions`](../.tool-versions).

```console
$ mise install lean
```

Run Lake through mise when its shims are outside your shell's search path.

```console
$ mise exec lean -- lake env lean --version
```

## Check the package

Run the following checks from the repository root. Regenerate the committed
[manifest](../lake-manifest.json) from the [Lake configuration](../lakefile.toml).

```console
$ lake --wfail update
```

An unchanged package should produce an identical manifest.

```console
$ git diff --exit-code -- lake-manifest.json lean-toolchain
```

Build the default library target. Warnings fail the build, including
missing documentation on public declarations.

```console
$ lake --wfail build
```

Run Lake's built-in lint checks with the missing documentation linter.

```console
$ lake --wfail lint --builtin-only --linters=.missingDocs
```

Check that a separate Lean process can import the compiled module.

```console
$ printf 'import Tmux\n#check Tmux.Connection\n' | lake env lean -DwarningAsError=true --stdin
```

Check the patch for whitespace errors.

```console
$ git diff --check
```

When changing the Lean release, update both toolchain pins and regenerate
the manifest. Review the diff before committing it. See the
[Lake reference for the pinned release][lake]
for package configuration and dependency resolution.

[lake]: https://lean-lang.org/doc/reference/4.36.0/Build-Tools-and-Distribution/Lake/

## Package layout

The package follows Lake's `lib` template. To compare the starter files,
use `lake init libtmux lib` in an empty directory or `lake new libtmux lib.toml`
to create a new directory. Both generate the same library layout.

Use `libtmux` for the dependency name and `Tmux` for the target and root
module. Lake would infer `Libtmux` from the package name. Its default `std`
template would also create an executable. The only executable here is the
`tmuxTests` driver rooted at `Tests.Main`. Keep tests out of `import Tmux`.

## What CI checks

The [workflow](workflows/ci.yml) compares both version pins,
checks the relative `CLAUDE.md` link and regenerates the manifest on Linux.
It uses [Lean Action][action] for toolchain setup, then builds, lints and
checks the public import. Run [the same package checks](../scripts/Check.lean)
locally. These include explicit per-module linting, `lake test`, a failing
assertion and expected diagnostics for missing documentation and wrong IDs.

```console
$ lean --run scripts/Check.lean
```

For live tests, build the driver first.

```console
$ lake --wfail build tmuxTests
```

Run the live suite with the tmux on `PATH`.

```console
$ lean --run scripts/Live.lean
```

The runner compiles a [Linux supervisor](../scripts/Supervisor.lean) in
a temporary directory with the pinned Lean toolchain. Test the supervisor
itself with a leaked file, an orphaned child and a failed command.

```console
$ lean --run scripts/Live.lean self-test
```

To build one release in a new directory, install Automake, Bison and
the development files for libevent and ncurses, then run the build script.

```console
$ lean --run scripts/BuildTmux.lean 3.3a /tmp/tmux-3.3a
```

Check a full cell against an exact release. Substitute your own path.

```console
$ LIBTMUX_TEST_TMUX=/tmp/tmux-3.3a/tmux lean --run scripts/Live.lean matrix 3.3a
```

For the negative 3.3 cell, also pass the absolute path of a 3.8a executable
as the second argument. CI builds each tag at the commit in
[the release list](../scripts/tmux-versions.txt). To verify a pushed commit
in a new Lake project, pass its full Git revision.

```console
$ lean --run scripts/Consumer.lean "$(git rev-parse HEAD)"
```

The [Batteries package][batteries] and [Aesop workflow][aesop] show how
Lean projects declare test drivers in TOML and run Lake with `--wfail`.
The [Import Graph workflow][graph] also runs a package-specific check after
Lean Action sets up the toolchain.

[action]: https://github.com/leanprover/lean-action/tree/ba3fdfe5c4476c925da13bf11a005ddb47e47aee
[batteries]: https://github.com/leanprover-community/batteries/blob/7ff8340f517efe4a0ffb8c43926d8e464bfe982b/lakefile.toml
[aesop]: https://github.com/leanprover-community/aesop/blob/b6c08e4ab3d2e53692e6ff1d59c05756b30633a7/.github/workflows/build.yml
[graph]: https://github.com/leanprover-community/import-graph/blob/8ed31b1765ebc5b43f2076e6c166c578db04cc12/.github/workflows/build.yml

## Isolate tmux

For live tests and executable examples, select the tmux binary with
`LIBTMUX_TEST_TMUX`. Treat an empty or whitespace-only value as unset.
Local tests then resolve `tmux` on `PATH`. A job that requires a specific
release must verify the selected binary and the daemon it reaches. Keep
the test selector out of library code.

Except when testing ambient discovery, clear `TMUX`, `TMUX_PANE`,
`LIBTMUX_SOCKET`, `LIBTMUX_SOCKET_PATH` and any legacy selector such as
`LIBTMUX_SOCKET_NAME` for both the test process and its tmux children.

Use a fresh directory with mode `0700` and pass a private socket path
with `-S`. If a test needs default or named sockets, set `TMUX_TMPDIR` and
`LIBTMUX_TEST_SANDBOX` to that directory. Before starting or stopping
the server, check that both values are nonempty and match the directory
the fixture owns. The [harness](../scripts/Live.lean) uses only `-S` and also
sets the pair to an owned directory. It reaps orphaned descendants, checks
for surviving processes and requires an empty sandbox on return.

Bound waits and clean up on success, failure and cancellation. Stop only
the server the fixture started, wait for exit and remove the private
directory. When a supervisor supplies the server, leave its daemon,
socket and run data to the supervisor.

## Submit a change

Follow the [organization's contribution policy][policy] and the
[writing guide](WRITING.md). Target `master` in `libtmux/libtmux-lean`.
Explain what changes for the reader or caller and list the checks you ran.
Keep changes to the shared artwork in the assets repository and refresh
the [asset inventory](../assets/source.json) when copying a new revision.

[policy]: https://github.com/libtmux/.github/blob/main/AI_POLICY.md
