# Run the development scripts

Start in the repository root with [Lean 4.36.0](../lean-toolchain).
These programs run outside the [Lake targets](../lakefile.toml). A consumer
importing `Tmux` needs none of them. See
[Contributing](../.github/CONTRIBUTING.md) for toolchain setup and
[Writing](../.github/WRITING.md) for the review rules.

## Check the package offline

[Check.lean](Check.lean) runs the package job from
[CI](../.github/workflows/ci.yml). Use a clean checkout with Git and the pinned
toolchain. The job needs no tmux server. It stops at the first unexpected
result.

```console
$ lean --run scripts/Check.lean
```

It compares toolchain pins, refreshes the Lake manifest and fails on drift.
It builds every library module, checks imports and lint, runs the counted
[test driver](../Tests/Main.lean) and checks expected compiler diagnostics.
A deliberate failed assertion must fail with the right message.

Lake 4.36 [imports each named module][lint-source] into a fresh environment.
The script runs the default lint check and then lints every module in
groups of four to bound peak memory on CI. Each command appears in the log
before it runs. Copy a failing group to repeat just that check.

[lint-source]: https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/BuiltinLint.lean#L456-L467

Run one diagnostic check by compiling
[Diagnostics.lean](../Tests/Diagnostics.lean). A changed message can indicate
that a different part of the example failed. Read the entire error before
updating the expected text.

```console
$ lake env lean Tests/Diagnostics.lean
```

[Axioms.lean](Axioms.lean) traverses library theorems and their dependencies
at elaboration time. It rejects library axioms and any assumption beyond
`propext`, `Classical.choice` and `Quot.sound`. The count includes generated
lemmas. The offline check injects a proof admitted with `sorry` on stdin
and requires the audit to identify `sorryAx`. See the
[proof assumptions](../docs/proofs.md#audit-the-assumptions). Build the
optional [proof modules](../Tmux/Proofs.lean) first.

```console
$ lake --wfail build Tmux.Proofs +Tmux.Control
```

```console
$ lake env lean -DwarningAsError=true scripts/Axioms.lean
```

## Check the documentation

[DocLint.lean](DocLint.lean) uses the pinned Lean parser to find missing
module, declaration, constructor and field docs in library code, scripts,
examples and tests. It checks whitespace, line length and final newlines.
The parser runs when Lean elaborates the file. No `--run` is needed.

```console
$ lean -DwarningAsError=true scripts/DocLint.lean
```

[Documentation.lean](Documentation.lean) compares marked Lean fences with
[the examples](../Examples), follows relative links and Markdown headings,
checks explicit link labels and checks this script inventory. It skips
remote HTTP destinations. Open those separately during review.

```console
$ lean --run scripts/Documentation.lean
```

Edit the example first. Use this command to replace only the marked code,
then review the diff and rerun the example on a private server.

```console
$ lean --run scripts/Documentation.lean --write
```

## Regenerate support claims

[Capabilities.lean](Capabilities.lean) reads the
[runtime rules](../Tmux/Support.lean) and checks the referenced Lean names.
Build `Tmux` and `Tmux.Control` first. With `--check` it compares bytes and leaves the supplied
file alone.

```console
$ lake env lean --run scripts/Capabilities.lean --check capabilities.json
```

Without arguments it writes JSON to standard output. Inspect the diff before
replacing the [manifest](../capabilities.json). Keep the reviewed file if
elaboration fails or an unrelated rule changes.

```console
$ lake env lean --run scripts/Capabilities.lean > .lake/capabilities.json
```

```console
$ git diff --no-index capabilities.json .lake/capabilities.json
```

[Guards.lean](Guards.lean) supplies a request just outside each supported
boundary. [RemoveGuards.lean](RemoveGuards.lean) first runs the real checks,
then disables the protections in a temporary copy of the pure classifier.
Every claim must fail there. No test in that copy launches tmux.

```console
$ lean --run scripts/RemoveGuards.lean
```

If the copy cannot find a declaration, compare the replacement pattern with
the real guard. If a case stays green, check that the witness reaches that
guard and fails for the intended reason on the original code.

## Run live tests

Build the driver. Install a C compiler, Linux headers, GNU coreutils and
`which`. Choose a stable tmux release from the
[compatibility table](../docs/compatibility.md).

```console
$ lake --wfail build tmuxTests
```

[Live.lean](Live.lean) compiles [Supervisor.lean](Supervisor.lean) into a
temporary executable. The supervisor uses Linux child adoption to catch
surviving descendants. It resolves `LIBTMUX_TEST_TMUX` or falls back to
`tmux` on `PATH` for an unset or blank value.

```console
$ lean --run scripts/Live.lean
```

Each run clears inherited socket selectors, checks ownership and mode
`0700` and gives the child a fresh temporary directory. The library uses
private `-S` sockets. A file left behind, a surviving descendant or a
nonzero exit fails the run. The default timeout is 90 seconds.

Check those failure paths with deliberately broken fixtures.

```console
$ lean --run scripts/Live.lean self-test
```

Select a particular run with `--expect VERSION`, `--seconds N` and
`-- COMMAND ...` in that order. All three are optional. Use this form
for a single live suite, replacing `wire` with `process`, `operations`,
`lifecycle`, `settings`, `layouts`, `control` or `control-pipe` as needed.

```console
$ lean --run scripts/Live.lean --seconds 60 -- .lake/build/bin/tmuxTests wire
```

On a cleanup failure, inspect the named path or child and fix the owning
scope. Never stop a server found through an ambient or default socket.
See [fixture isolation](../.github/CONTRIBUTING.md#isolate-tmux).

## Compare listing strategies

After building the driver, run [Compare.lean](Compare.lean) with the
[same supervisor](#run-live-tests) and `LIBTMUX_TEST_TMUX` setting.
It takes no arguments. The matrix runs it on every supported release.

```console
$ lean --run scripts/Live.lean -- lake env lean --run scripts/Compare.lean
```

The script starts an isolated daemon and two sessions. It compares the
same six ordered lines for serial requests, three parallel borrowers,
one native command group and a [warm control client](../docs/control.md).
Below 3.7 it checks the explicit refusal instead of attaching.

Each result reports a setup interval, listing interval and cleanup
interval in nanoseconds. The process count covers new tmux clients for
the listing, including daemon qualification. `setupClients` separately
counts qualification and attachment during setup. Binary version checks,
the fixture daemon and independent observations of attached clients are
outside these counts. The figures describe one idle fixture. Writes
between listings can change the results.

A different order, unexpected client count, command error or cleanup
failure fails the run. Check the first differing row and the release
before comparing timings. See the [control tests](../Tests/Control.lean)
for reply order and [pipe tests](../Tests/ControlPipe.lean) for failures.

## Reproduce one release job

[BuildTmux.lean](BuildTmux.lean) fetches a full Git revision from the
[release list](tmux-versions.txt), builds in a new directory and checks
the resulting version. Install Automake, Bison, libevent and ncurses
development headers first. Choose a path that does not exist.

```console
$ lean --run scripts/BuildTmux.lean 3.3a /tmp/tmux-3.3a
```

An interrupted build leaves the directory for inspection. A successful
build leaves a local executable. No install step changes the host's tmux.
Use that binary in the matching release job.

```console
$ LIBTMUX_TEST_TMUX=/tmp/tmux-3.3a/tmux lean --run scripts/Live.lean matrix 3.3a
```

The matrix runs [Replacement.lean](Replacement.lean) under the supervisor.
A separate owner observes a borrowed daemon and a replacement with reused
IDs. Pass a second executable after the release to test the newer client
against an older daemon. CI checks 3.3a and 3.8a and runs the 3.8a client
against the 3.3a daemon. Use the same command with other pinned versions
to [check a feature boundary](../docs/compatibility.md#qualify-the-library).
For the 3.3 refusal case, supply the 3.8a client as the second executable.

## Check a consumer

[Consumer.lean](Consumer.lean) needs a full, pushed Git commit from the
public library repository. Set `LIBTMUX_TEST_TMUX` as for a live run.

```console
$ lean --run scripts/Consumer.lean "$(git rev-parse HEAD)"
```

It creates a temporary Lake project, checks the public URL, resolved
revision and dependency count, compiles a downstream theorem and runs
the installed examples through the supervisor. The internal `installed`
mode of `Live.lean` expects this prepared project. A missing Git revision
fails during dependency resolution. Check the push before retrying.
