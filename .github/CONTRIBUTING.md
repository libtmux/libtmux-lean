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
