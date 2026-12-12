# Contributing

The Lean port has package metadata and artwork. There is no client module,
build target or test driver yet. Checking the package requires only Lean and
its bundled build tool, Lake.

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

Run Lake from the repository root. This reads [`lakefile.toml`](../lakefile.toml)
and regenerates [`lake-manifest.json`](../lake-manifest.json). Treat warnings
as errors.

```console
$ lake --wfail update
```

An unchanged package should produce an identical manifest.

```console
$ git diff --exit-code -- lake-manifest.json lean-toolchain
```

Check the patch for whitespace errors.

```console
$ git diff --check
```

When changing the Lean release, update both toolchain pins and regenerate
the manifest. Review the diff before committing it. See the
[Lake reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
for package configuration and dependency resolution.

## What CI checks

The [scaffold workflow](workflows/scaffold.yml) compares both version pins,
checks the relative `CLAUDE.md` link and regenerates the manifest on Linux.
It uses [Lean Action][action] for toolchain setup. There are no dependencies
to cache and no build or test targets to run.

The [Batteries package][batteries] and [Aesop workflow][aesop] show how
Lean projects declare test drivers in TOML and run Lake with `--wfail`.
The [Import Graph workflow][graph] also runs a package-specific check after
Lean Action sets up the toolchain.

[action]: https://github.com/leanprover/lean-action/tree/ba3fdfe5c4476c925da13bf11a005ddb47e47aee
[batteries]: https://github.com/leanprover-community/batteries/blob/7ff8340f517efe4a0ffb8c43926d8e464bfe982b/lakefile.toml
[aesop]: https://github.com/leanprover-community/aesop/blob/b6c08e4ab3d2e53692e6ff1d59c05756b30633a7/.github/workflows/build.yml
[graph]: https://github.com/leanprover-community/import-graph/blob/8ed31b1765ebc5b43f2076e6c166c578db04cc12/.github/workflows/build.yml

## Isolate tmux

For changes that exercise tmux, clear `TMUX` and `TMUX_PANE`. Give each run
a private temporary directory and its own socket selected with `tmux -S`.
Bound waits and clean up on failure as well as success. Stop only the server
the run started and check that it exited.

## Submit a change

Follow the [organization's contribution policy][policy] and the
[writing guide](WRITING.md). Target `master` in `libtmux/libtmux-lean`.
Explain what changes for the reader or caller and list the checks you ran.
Keep changes to the shared artwork in the assets repository and refresh
the [asset inventory](../assets/source.json) when copying a new revision.

[policy]: https://github.com/libtmux/.github/blob/main/AI_POLICY.md
