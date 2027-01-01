# Run the development scripts

Start in the repository root with [Lean 4.37.1](../lean-toolchain).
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

The same check compares the [docs action's pin](../.github/workflows/docs.yml)
with the [shared build instructions](../docs/libtmux.org.md#update-the-shared-workflow-pin).
A branch name or an older revision in the guide fails before Lake
runs. Review the upstream action before updating the pin.

Lake 4.37 [imports each named module][lint-source] into a fresh environment.
The script runs the default lint check and then lints every module in
groups of four to bound peak memory on CI. Each command appears in the log
before it runs. Copy a failing group to repeat just that check.

[lint-source]: https://github.com/leanprover/lean4/blob/v4.37.1/src/lake/Lake/CLI/BuiltinLint.lean#L456-L467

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
examples and tests. The module introduction must precede the first
declaration, including an anonymous example. A later section comment
cannot replace it. The checker also verifies whitespace, line length
and final newlines.
The parser runs when Lean elaborates the file. No `--run` is needed.

```console
$ lean -DwarningAsError=true scripts/DocLint.lean
```

[Documentation.lean](Documentation.lean) compares marked Lean fences with
[the examples](../Examples). Each program must be followed by its own
expected output. Swapping two output markers fails before `--write` can
change either example. The checker also follows relative links and Markdown
headings in the guides and [changelog](../CHANGELOG.md). It checks explicit
link labels and this script inventory. Open remote HTTP destinations
separately during review.

```console
$ lean --run scripts/Documentation.lean
```

Run the [offline tests](../Tests/Query.lean) from the repository root
after editing the [query guide](../docs/queries.md). They decode its
complete JSON request and each inline predicate array, then compare the
results with the intended typed predicates.

```console
$ lake --wfail test
```

For a Lean example, edit its source first. Use this command to replace
only the marked code, then review the diff and rerun the example on a
private server.

```console
$ lean --run scripts/Documentation.lean --write
```

## Export the Lean reference

From a clean public checkout on Lean 4.37.1, run
[Reference.lean](Reference.lean). It requires Git and GNU `sha256sum`.
The script builds the library and runs its guide and capability checks.
[Export.lean](../docbuild/Export.lean) then asks the compiler for names,
signatures, documentation, import paths and source locations.

```console
$ lean --run scripts/Reference.lean
```

The result is `.lake/lean-api.json` in the library checkout. Compare
it with an independent second extraction before handing it to the
[site renderer](../docs/libtmux.org.md). This checks the exact bytes.

```console
$ lean --run scripts/Reference.lean --check
```

The last argument can point to a separate clean library checkout. Use
`LIBTMUX_DOCS_SOURCE_SHA` and `LIBTMUX_DOCS_LEAN_EXPORTER_SHA` to require
the exact source and exporter revisions. The script verifies both commits
before and after the build. A mismatch or a missing public name stops
the export. Resolve the discrepancy in the relevant checkout and rerun
without `--check`. Never edit the JSON to make it match the site.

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
$ lake --wfail build tmuxTests Tmux.Proofs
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
nonzero exit fails the run. The default timeout is 240 seconds for the
whole suite and 90 seconds for a command of your own.

Check those failure paths with deliberately broken fixtures.

```console
$ lean --run scripts/Live.lean self-test
```

Select a particular run with `--expect VERSION`, `--seconds N` and
`-- COMMAND ...` in that order. All three are optional. Use this form
for a single live suite, replacing `wire` with `process`, `operations`,
`lifecycle`, `settings`, `layouts`, `control`, `control-pipe` or `programs`
as needed.

```console
$ lean --run scripts/Live.lean --seconds 60 -- .lake/build/bin/tmuxTests wire
```

On a cleanup failure, inspect the named path or child and fix the owning
scope. Never stop a server found through an ambient or default socket.
See [fixture isolation](../.github/CONTRIBUTING.md#isolate-tmux).

## Stress connection lifetimes

On Linux with a supported tmux release, run [Stress.lean](Stress.lean)
from a built checkout. It overlaps three private owners in each of three
rounds. Each owner borrows its own socket and runs two reads beside a
cancelled write. One callback per round fails deliberately. The script
joins every worker, verifies the original title and checks that each
private socket and directory is gone. The supervisor checks descendants.

```console
$ lean --run scripts/Live.lean -- lake env lean --run scripts/Stress.lean
```

Expect `Closed 9 private servers after concurrent requests`. If a round
fails, check its scope name and the cleanup diagnostics. Run
[the cancellation example](../docs/cancel.md) to isolate a single owner.
The 3.3a and 3.8a jobs repeat this test in the [consumer](#check-a-consumer).

## Compare listing strategies

After building the driver, run [Compare.lean](Compare.lean) with the
[same supervisor](#run-live-tests) and `LIBTMUX_TEST_TMUX` setting.
It takes no arguments. Both live CI jobs run the comparison. When
checking another supported release, the [release runner](#reproduce-one-release-job)
includes the same comparison.

```console
$ lean --run scripts/Live.lean -- lake env lean --run scripts/Compare.lean
```

The script starts an isolated daemon and two sessions. It compares the
same six ordered lines for serial requests, three parallel borrowers,
one native command group and a [warm control client](../docs/control.md).
Supported releases from 3.3a attach directly; the refusal branch covers
older daemons when invoked directly.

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

## Benchmark snapshots and control streaming

[Benchmark.lean](Benchmark.lean) measures a 50+ pane snapshot, narrow
[`Connection.queryRows`](../Tmux/Connection.lean) versus full
[`Connection.snapshot`](../Tmux/Connection.lean), per-operation title
latency on `Connection` versus `Control`, and sustained control-mode
`.bytes` streaming throughput on one isolated private server.

```console
$ LIBTMUX_TEST_TMUX=/usr/bin/tmux lake env lean --run scripts/Benchmark.lean
```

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
IDs. Each supported daemon uses its own client first. Pass another client
after the daemon release to repeat the check across versions. For example,
run the 3.8a daemon with both its own client and 3.8.

```console
$ lean --run scripts/BuildTmux.lean 3.8 /tmp/tmux-3.8
```

```console
$ lean --run scripts/BuildTmux.lean 3.8a /tmp/tmux-3.8a
```

```console
$ LIBTMUX_TEST_TMUX=/tmp/tmux-3.8a/tmux \
    lean --run scripts/Live.lean matrix 3.8a /tmp/tmux-3.8/tmux
```

[CI](../.github/workflows/ci.yml) tests 3.3a and 3.8a with their own
clients and runs the 3.8a client against the 3.3a daemon. To
[check feature boundaries](../docs/compatibility.md#qualify-the-library)
locally, also run that client against 3.3, 3.6b, 3.7, 3.7a and 3.8.
The 3.3 check requires the 3.8a client and must
refuse the daemon before any mutation. The [borrower](../Tests/Live.lean)
checks both versions and the daemon's support for named buffer deletion,
control mode and JSON layouts. If a version differs, check the paths
above and the `Borrowing with client` line in the job log.

On 3.8a, the wrapper separately rejects temporary buffer deletion
after a successful paste. The owner checks
the retained contents and removes its own buffer. Use
[the cleanup report](../docs/cancel.md#account-for-cleanup) to distinguish
the two outcomes.

## Check a consumer

[Consumer.lean](Consumer.lean) needs a full, pushed Git commit from the
public library repository. Set `LIBTMUX_TEST_TMUX` as for a live run.

```console
$ lean --run scripts/Consumer.lean "$(git rev-parse HEAD)"
```

It creates a temporary Lake project, checks the public URL, resolved
revision and dependency count, compiles downstream theorems and runs
every installed example through the supervisor. The linked-pane example
is the built executable. The other examples run from the Git dependency.
The program example needs the release that `program-owned` names in the
installed [manifest](../capabilities.json). On an older tmux the run must
print nothing and stop at `program-owned unavailable on tmux` with that
release, and the supervisor must find nothing left behind.

For the [offline example](../docs/offline.md), append `--pure`. This mode
builds and runs a downstream executable without launching the supervisor
or requiring tmux. CI removes tmux before running it.

```console
$ lean --run scripts/Consumer.lean "$(git rev-parse HEAD)" --pure
```

Verify the exact Git dependency and every program in the
[README](../README.md#install-from-git) independently of the branch tip.

```console
$ lean --run scripts/Consumer.lean --readme
```

On pull requests that edit README recipes for unreleased APIs, pass `--rev` to
check the README's dependency syntax while testing its examples against the
proposed revision.

```console
$ lean --run scripts/Consumer.lean --readme --rev "$(git rev-parse HEAD)"
```

The check uses the same temporary project for each example. It writes the
displayed program to `Main.lean` and the following output to `Main.expected`.
Lake rebuilds the executable before each run. The supervisor checks its
exit status, the entire output and cleanup. An old dependency can have
different examples, so compare against the output the reader sees.

The internal `installed` and `readme` modes of `Live.lean` expect this
prepared project. A missing Git revision fails during dependency resolution.
Check the push before retrying. An unexpected dependency count indicates
a change to the runtime graph. Inspect the manifest before accepting it.
