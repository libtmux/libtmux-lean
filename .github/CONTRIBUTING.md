# Contributing

Build the `libtmux` package with Lean and its bundled build tool, Lake.
The default target is the empty `Tmux` library. The package has no client
operations or test driver yet. These checks do not require tmux.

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

Run Lake's built-in lint checks. An empty module has no declarations for
environment linters to inspect.

```console
$ lake --wfail lint
```

Check that a separate Lean process can import the compiled module.

```console
$ printf 'import Tmux\n' | lake env lean -DwarningAsError=true --stdin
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
template would also create an executable. Keep this package library-only
and add a test driver with the first executable tests.

## What CI checks

The [scaffold workflow](workflows/scaffold.yml) compares both version pins,
checks the relative `CLAUDE.md` link and regenerates the manifest on Linux.
It uses [Lean Action][action] for toolchain setup, then builds, lints and
checks the public import.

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
the fixture owns. Explicit `-S` fixtures can omit this pair.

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
