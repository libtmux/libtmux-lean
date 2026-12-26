# Contributing

Build the `libtmux` package with Lean and its bundled build tool, Lake.
The default target builds `Tmux`. The offline suite exercises `Tmux.Pure`.
Live tests use Linux, stable tmux 3.3a or later, `cc`, Linux headers,
GNU coreutils and `which`. The [script manual](../scripts/README.md)
covers each program outside the library.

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
[manifest](../lake-manifest.json) from the
[Lake configuration](../lakefile.toml).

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
$ printf 'import Tmux\n#check Tmux.Connection\n' | \
    lake env lean -DwarningAsError=true --stdin
```

Check the patch for whitespace errors.

```console
$ git diff --check
```

When changing the Lean release, update both toolchain pins and regenerate
the manifest. Review the diff before committing it. See the
[Lake reference for the pinned release][lake]
for package configuration and dependency resolution.

Run the [documentation checks](../scripts/README.md#check-the-documentation)
when editing any declaration, example or Markdown page. The pinned release
checks references in Verso docstrings. See [Writing](WRITING.md) for
linking, tested examples and the formatting rules.

[lake]: https://lean-lang.org/doc/reference/4.37.1/Build-Tools-and-Distribution/Lake/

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
$ lake --wfail build tmuxTests Tmux.Proofs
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

[CI](workflows/ci.yml) runs live checks on 3.3a and 3.8a. Use the
[compatibility table](../docs/compatibility.md#qualify-the-library) to
choose additional [pinned releases](../scripts/tmux-versions.txt) for a
change to a feature boundary. To test refusal on 3.3, pass the absolute
path of a 3.8a client after the daemon release. See the
[release job](../scripts/README.md#reproduce-one-release-job) for more
client and daemon pairs.

To verify a pushed commit in a new Lake project, pass its full Git revision.
The [consumer checks](../scripts/README.md#check-a-consumer) also run the
programs in the README against its pinned dependency and verify that
the offline package installs without tmux.

```console
$ lean --run scripts/Consumer.lean "$(git rev-parse HEAD)"
```

[action]: https://github.com/leanprover/lean-action/tree/ba3fdfe5c4476c925da13bf11a005ddb47e47aee

## Add a test or a guide

Choose the boundary you need to exercise. Each layer can catch a mistake
that the other layers accept.

- [Lean's test tree][leantests] separates elaboration, rejection and execution.
  Put type mistakes in [Diagnostics.lean](../Tests/Diagnostics.lean) with
  `#guard_msgs`. Match the specific error in a separate compiler process
  when checking imports or exit status. Use [pure tests](../Tests/Core.lean)
  for values and malformed bytes. Compare [native output](../Tests/Wire.lean)
  on an isolated server for claims about tmux.
- [Batteries][batteries] and [Aesop][aesop] use a Lake test driver and a
  separate test library with module globs. Add a module under `Tests/`
  and register its counted suite in [Tests.Main](../Tests/Main.lean).
  The glob includes modules in the test library. The driver chooses which
  assertions actually run. Keep live effects out of the default suite.
- [mathlib's Lake configuration][mathlib] enables script documentation
  checks. Follow its [script index][scripts] pattern in our
  [manual](../scripts/README.md). The parser also checks private helpers,
  record fields, constructors, tests and examples.
- [Verso's user guide][verso] validates release entries during assembly.
  Our [guide check](../scripts/Documentation.lean) rejects stale examples
  and missing local links before the live suite compares the displayed
  output with a real process. Use
  [checked references](WRITING.md#document-lean-code) for related Lean
  declarations.
- [doc-gen4][docgen] recommends an isolated documentation build. Keep site
  tooling outside the [consumer manifest](../lake-manifest.json). Verify
  the [reference](../docs/libtmux.org.md) at the same Git revision as the
  examples.

The formatting checks use the [pinned Std guide][style] and
[DocLint.lean](../scripts/DocLint.lean). [Canolean 0.1.1][canolean] refuses
`#guard_msgs` and `run_cmd` in this tree. To evaluate coverage with that
version installed, build the library first, then use read-only mode.

```console
$ canolean --check --ext verso --lake Tmux.lean Tmux Tests Examples scripts
```

Exit 2 indicates a formatter error, including unsupported syntax. Before
adopting a new version, format a disposable checkout twice. Require an
unchanged second pass, preserved comments and a clean package check.

[leantests]: https://github.com/leanprover/lean4/blob/v4.37.1/tests/README.md
[batteries]: https://github.com/leanprover-community/batteries/blob/18769424d1fbdc9c879be31a1c59d2f3aa5622b1/lakefile.toml
[aesop]: https://github.com/leanprover-community/aesop/blob/ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2/lakefile.toml
[mathlib]: https://github.com/leanprover-community/mathlib4/blob/v4.37.1/lakefile.lean
[scripts]: https://github.com/leanprover-community/mathlib4/blob/v4.37.1/scripts/README.md
[verso]: https://github.com/leanprover/verso/blob/df1f1b371ac1dddb9f817ac91e54f4745ab6e0df/doc/UsersGuide/Releases/Assemble.lean
[docgen]: https://github.com/leanprover/doc-gen4/blob/v4.37.1/README.md
[style]: https://github.com/leanprover/lean4/blob/v4.37.1/doc/std/style.md
[canolean]: https://docs.rs/canolean/0.1.1/canolean/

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
