# Changelog

## Unreleased

### Added

- Run a program in its own pane and read its exit status or signal with
  `Connection.runProgram`, `Connection.startProgram` and
  `Connection.withProgram`. `Connection.runProgramReport` and
  `Connection.withProgramReport` keep the result when the pane could not be
  removed. Arguments reach the program as written, output
  is bounded and the created pane is removed afterwards. The end of the
  output can be missing when the program exits right after writing, while
  its exit is exact. Requires stable tmux 3.7 or newer, the release
  `program-argv` and `program-owned` name in
  [capabilities.json](capabilities.json). An older daemon gets
  `Error.unsupported` naming `program-owned` and no pane.
  `OwnedProgram.terminate` lets the daemon signal the process the handle
  started, also across PID namespaces, and raises `Error.protocol` when the
  daemon cannot identify it. A pane that somebody
  respawned raises `Error.stale` instead of the replacement's exit and
  output, and `OwnedProgram.close` leaves it alone. The guide names one
  respawn that tmux 3.8 does not show. A start that finds another client's
  program in its new pane leaves it there and raises `Error.cleanup`. A
  daemon that ended or lost its socket raises `Error.absent` from every
  start and every call on the handle. Only a `withProgram` body that failed
  for another reason gives `Error.cleanup`, with its error inside. See
  [the program guide](docs/commands.md#run-a-program-and-read-its-exit-status)
  and [Examples/Program.lean](Examples/Program.lean). (#78)

### Changed

- Add the constructors `programArgv` and `programOwned` to `Capability`. A
  `match` that lists every constructor stops compiling until it names them.
  (#78)

## 0.2.0 - 2026-12-20

### Fixed

- Require space delimiters on `%session-changed`, `%window-renamed`,
  `%window-pane-changed`, `%layout-change`, `%client-session-changed`, and
  `%subscription-changed` in `Tmux/Control/Protocol.lean`. (#62)
- Parse `Endpoint.parseTmuxEnv` from the right so Unix socket paths containing
  commas remain intact and inputs missing `<pid>` or `<session>` return `none`. (#62)
- Join any in-flight `stopGroup` task in `Control/Transport.lean` `shutdown`
  before `collect` reaps the control child PID. (#61)

### Changed

- Fix `decodePanes` reference in `docs/queries.md` and `Version.qualify` link
  in `docs/compatibility.md`. (#62)
- Document `Handle.read 1`, `Std.Condvar`, `Gate` backoff, and measured
  `scripts/Benchmark.lean` throughput in `docs/control.md`. (#62)
- Print readable status/mode labels and honest control-mode fallback text in
  [Examples/Workspace.lean](Examples/Workspace.lean). (#62)
- Switch `Protocol.Cursor` and `decodeUntil` to direct `ByteArray` indexing
  without intermediate `List` allocation, replace `.toList.toArray` in `Json`
  and `Layout`, and drop trivial `.toList` calls in `Command.lean`,
  `Operations.lean`, and `Support/Native.lean`. (#61)
- Prove `Layout.WellFormed` and `Tile.Valid` directly from `Layout.parse` and
  remove the redundant runtime check. (#61)
- Add `scripts/Benchmark.lean`, [docs/cheatsheet.md](docs/cheatsheet.md), and
  runnable [Examples/Workspace.lean](Examples/Workspace.lean). (#61)
- Refresh `README.md` for `v0.2.0` APIs and document the 1 to 5 ms bounded
  sleep backoff on `Gate`. (#61)
- Collapse the four duplicated query predicate languages and proofs into
  generic `Pred α` with `Matches`, preserving v1 JSON wire tokens and adding
  symmetric `decodePanes`, `decodeSessions`, `decodeWindows`, and
  `decodeClients`. (#60)
- Add deduplicated narrow `Connection.queryRows`, `Query.fetchRows`, and
  `Query.explainRows` reusing the unified `Pred.eval` evaluator with deadline
  checking. (#60)
- Add `MonadLift IO TmuxIO`, rename shadowing variants (`Selection.noneMatch`,
  `Quantifier.any`, `Quantifier.all`, `Quantifier.noneMatch`), and standardize
  trailing `request : RequestOptions`. (#60)
- Switch `RequestOptions.timeout` to `Std.Time.Millisecond.Offset`. (#60)
- Add opt-in ambient discovery helpers (`Endpoint.parseTmuxEnv`, `fromEnv?`,
  `default?`, `withCurrentServer`, `withDefaultServer`). (#60)
- Update `docs/architecture.md` and `docs/queries.md` for renamed query and
  selection declarations. (#60)
- Make `Tmux/Support/Versions.lean` import-free and expose typed
  `UnsupportedFeature` (`Capability`, `Defect`, `NativeFeature`) on
  `Error.unsupported`. (#59)
- Replace `*TypedOption` with indexed `OptionKey : Type → Type` (including all
  five `RemainOnExit` values: `off`, `on`, `failed`, `key`, `failed-key`) and
  unify `setOption`, `getOption`, and `unsetOption` on `Connection` and
  `Control`. (#59)
- Add typed `Control.Notification` parsing in `Tmux/Control/Protocol.lean`. (#59)
- Match only unambiguous `pane-border-style` and `pane-active-border-style`
  prefixes in `Tmux/Support/Native.lean`. (#59)
- Seal `Tmux.Internal.*` inside `Tmux/Scope.lean` (replacing
  `Tmux/Internal/Engine.lean`) and stop re-exporting `Tmux.Internal.Channel`
  and `Tmux.Internal.Native` from `Tmux` and `Tmux.Control`. (#58)
- Add `TmuxClient` unifying `Command` execution across `Connection` (`Id`) and
  `Control` (`Control.Receipt`), split internal `Control.dispatch` from strict
  `Control.exchange`, add `Control.hasSession`, and expose `Connection.rawGroup`. (#58)
- Add `directory` (`-c`) to creation and split options, return
  `CreatedSession` / `CreatedWindow` with their initial `PaneRef`, add
  `client` (`-c`) and `closeExisting` (`-C`) to `PopupOptions`, and refuse
  `Control.displayPopup` without `client` or `closeExisting`. (#58)
- Add `EnsureStatus`, `Ensured`, `Connection.ensureSession`, and
  `Connection.ensureWindow` returning whether each target was created or reused,
  and reject shell lifecycle prerequisites inside console blocks in
  `scripts/Documentation.lean`. (#58)

## 0.1.2 - 2026-12-20

### Fixed

- Replace libuv timer and `Selectable.one` wakeup gates in
  `Tmux/Process.lean` with a monotonic-epoch `Gate` and bounded `IO.sleep`,
  eliminating the intermittent exit-139 SIGSEGV race on Lean 4.37.0. (#53)
- Make `Connection.hasSession` exact by reading `list-sessions` instead of
  `has-session -t`, preventing prefix, `$` session ID, client name/TTY, and
  target-delimiter false positives. (#53)
- Report `10` in `Query.explain.maximumLaunches` to match fallback and retry
  execution. (#53)
- Unwrap `mise` shims in `scripts/Supervisor.lean` when `LIBTMUX_TEST_TMUX` is
  unset. (#53)

### Changed

- Sync documentation, comments, and scripts to Lean `4.37.0` and add a
  toolchain-version drift check in `scripts/Documentation.lean`. (#53)
- Add `--readme --rev` to `scripts/Consumer.lean` for PR CI and add a
  `macos-latest` live job to [CI](.github/workflows/ci.yml). (#53)

## 0.1.1 - 2026-12-16

### What's changed

- Align [Compare.lean guidance](scripts/README.md#compare-listing-strategies)
  with 3.3a+ control attachment and sync
  [repository metadata](.github/repository.json) with `lakefile.toml`. (#45)

## 0.1.0 - 2026-12-16

### What's new

#### Lead README with everyday recipes and refresh docs

Rework `README.md` to lead with short everyday recipes (`First`, `Commands`,
`Query`), live control streaming (`Control`) and a capabilities summary table.
Modernize `Examples/` (`onePaneRef`, `oneSessionRef`, `oneWindowRef`, `oneIO`,
`Percent.ofNat 40`) and refresh [commands](docs/commands.md),
[queries](docs/queries.md) and [control](docs/control.md) for Unix
portability, compound snapshots, typed queries and expanded operations. (#44)

## 0.0.2 - 2026-12-16

### What's new

#### Improve Unix portability, sibling pinning and Lean 4.37 compatibility

Resolve `kill` from `PATH` instead of hardcoding `/bin/kill`, replace the
`/usr/bin/test` subprocess in socket pinning cleanup with pure-Lean
`symlinkMetadata` checks, parameterize Unix socket path limits via
`System.Platform.isOSX`, and add `PinPolicy` (`require | fallbackDirect`)
plus private sibling pin directories (`.lt-<tag>/l`) for borrowed cross-mount
sockets (`EXDEV`). Verify offline tests, live tests, `IO.Process` handling
and axiom checks on Lean `4.37.0` alongside the `4.36.0` pin. See
[compatibility](docs/compatibility.md) and [control](docs/control.md). (#42)

#### Eliminate polling loops and add typed control mode with 3.3a support

Replace `IO.sleep` polling and per-write control threads with race-free
`Selectable` wakeup gates, `CancellationToken` selectors, UV timers and a
single persistent control writer task. Index `Control` by `Delivery` so
mode-specific readers are enforced at compile time, add 0-subprocess
`Control.snapshot`, typed control command parity, and lower `Capability.control`
to tmux `3.3a` (retaining `3.7` for `refresh-client -A`). See
[control](docs/control.md) and [compatibility](docs/compatibility.md). (#40)

#### Amortize endpoint qualification and compound snapshot listings

Verify socket pin metadata locally via `symlinkMetadata` before spawning a
qualification `probe` subprocess, dropping normal single operations from 2
launches to 1 while still detecting server replacement and dead sockets.
Batch `Connection.snapshot` into one nonce-framed compound call decoded by
a formally verified section parser (`Protocol.decodeUntil`,
`decodeUntil_encodeRows`) with automatic fallback when `after-display-message`
hooks interfere. See the [architecture guide](docs/architecture.md) and
[query guide](docs/queries.md). (#38)

## 0.0.1 - 2026-12-16

### What's new

#### Expand native command coverage, open schemas and entity queries

Promote 22 tmux commands (`resize-pane`, `resize-window`, `swap-pane`,
`swap-window`, `respawn-pane`, `respawn-window`, `select-window`,
`set-environment`, `show-environment`, `pipe-pane`, `clear-history`,
`wait-for`, `copy-mode`, `display-popup`, `bind-key`, `unbind-key`,
`load-buffer`, `save-buffer`, `has-session`, `rotate-window`,
`switch-client`, `detach-client`) and `-e`/`-a`/`-X`/`-R`/`-N` flags
into reviewed support with `Connection.rawUnchecked` as an explicit
unchecked escape hatch, typed wrappers (`waitFor`, `PaneStep`
additions, session/window/buffer/env/key ops), open validated `Key`,
`Hook`, `OptionKey` and counted `Format` schemas (`FieldName`) and
typed `Query.sessions`/`windows`/`clients` requests with proofs. See the
[command guide](docs/commands.md) and [query guide](docs/queries.md). (#36)

#### Resolve selections directly and index snapshot lookups

Call `oneSessionRef`, `oneWindowRef`, `onePaneRef` or `oneLinkRef` to
turn a filtered selection into a bound handle in one step, or lift typed
errors in `TmuxIO` with `oneIO` and `oneIO?`. Iterate selections with
`for x in rows`, index single-key `Snapshot` lookups (`findSession?`,
`findWindow?`, `windowLinksIn`, `windowLinksFor`, `panesIn`, `clientsIn`)
via reverse hash maps, pass parsed `Layout` values to `applyLayout`
(or saved text to `applyLayoutSource`) and build constant-carrying
`Format.Schema` values with `Applicative`. See the
[layout example](Examples/Layout.lean) and
[architecture guide](docs/architecture.md). (#34)

#### Import `Tmux` from Lake

A Lean project can depend on `libtmux` and compile `import Tmux`.
The initial module establishes the package name and build target.
The [design guide](docs/architecture.md) explains how to count a pane
once when two sessions share its window. (#1)

#### Select a shared pane once

Use `snapshot.panes.filter` and `one` to choose one pane even when two
sessions link its window. Set its title through a checked reference.
The [linked pane example](Examples/Linked.lean) compares both snapshots
and handles the stale reference after the pane closes. (#2)

#### Save and rerun pane queries

Save a typed pane request, then call `Query.fetch` to read current rows.
Use `Selection.matching` to apply the same criteria to an earlier snapshot
without starting tmux. The [query guide](docs/queries.md) covers related
sessions, request validation and the cost of a fresh read. (#3)

#### Keep the result of a partial command plan

Split a pane, send literal text and press Enter as separate operations.
If a later send fails, `Plan.run` keeps the ID from a successful split.
The [command guide](docs/commands.md) shows how to inspect the result
before deciding what to do next. (#4)

#### Restore a checked window layout

Save a layout and check that each pane still belongs in its slot before
restoring the window. Inspect floating panes on tmux 3.7 and request modal
focus on 3.8. The [layout example](Examples/Layout.lean) changes a split
direction and restores it on a private server. (#6)

#### Watch a session in control mode

Import `Tmux.Control` to observe a session on tmux 3.7 or later. Choose
raw events, ordered pane bytes or snapshots that combine changes.
The [control guide](docs/control.md) covers loss, reconnecting and
screen polling without an attachment. (#9)

#### Prove what a successful selection contains

Import `Tmux.Proofs` to turn `rows.one = .ok pane` into a proof that
the selected array is exactly `#[pane]`. The [proof guide](docs/proofs.md)
lists the laws for decoding, linked windows, filtering and command
arguments and explains which facts apply only to captured data. (#10)

### Bug fixes

#### Refuse unsupported modal reads before IO

Reading `Format.paneModal` on a daemon older than tmux 3.8 now returns
`Error.unsupported` before starting a client. A combined projection
gets the same error even when its other fields are available. (#8)

#### Prevent an empty write from pasting old text

`setBuffer` and `pasteText` now return `Error.invalid` for empty text
before starting a client. A native empty write can leave the previous
buffer available for the next paste. To clear a name, use
[`deleteBuffer` on tmux 3.4 or newer](docs/commands.md#choose-the-scope). (#20)

#### Identify the missing end of a move or link

When a destination disappears, `movePane`, `linkWindow` and `moveWindow`
now report its ID in `Error.stale`. The source can still be used.
If tmux leaves the cause ambiguous, inspect the
[command failure](docs/commands.md#choose-the-scope) and refresh the
snapshot. (#21)

#### Keep hashes in session and window names

Use `build-#S` as a [session or window name](docs/commands.md#choose-a-session-or-window-name)
and the typed creation and rename calls keep the literal `#S`. Use
`raw` when you want tmux to expand the session name. (#22)

#### Protect existing paste buffers when a name would change

On tmux 3.7 and later, `setBuffer` and `renameBuffer` reject a destination
with a backslash before tmux can overwrite a different name. Use the
[exact name shown by tmux](docs/commands.md#choose-the-scope) to paste,
rename or delete an existing buffer. (#24)

#### Leave a moved window in its new slot

If window `7-edit` moves from slot 7 to 12, `moveWindow` and
`unlinkWindow` now return `Error.stale` for the old link. They leave
slot 12 alone even when tmux matches the old index by name. Take a
fresh snapshot and [resolve the current link](docs/commands.md#choose-the-scope)
before changing it. (#26)

### Documentation

#### Check the guides and their examples

Compare a program's output with the result printed in the guide.
The [writing guide](.github/WRITING.md) explains how to update the code
and expected output together. The [script manual](scripts/README.md)
lists the commands and the files and processes they create. (#7)

#### Try the installed package from a new Lake project

Start with the [Git installation](README.md#install-from-git). Follow the
recipes to [select recorded panes](docs/offline.md) without tmux,
[read a borrowed server](docs/projections.md) or
[inspect a cancelled write](docs/cancel.md). Each program includes
the output to expect. (#11)

#### Trace a public signature to its source

Use the [reference exporter](scripts/Reference.lean) to collect public
signatures, docstrings and source ranges from Lean. Select the library
and exporter revisions separately so a link opens the code a reader
installed. (#12)

#### Review the Lean site from a pull request

Download the guides and API reference from the documentation workflow.
The [build instructions](docs/libtmux.org.md) show how to check the Lake
revision, source links and example together. Pull request builds leave
publication disabled. (#13)

#### Follow each link to the right declaration

The [cleanup guide](docs/cancel.md) links to `ScopeReport.result`.
The [control guide](docs/control.md) links to `Control.Report.result`.
Each name now leads to the signature for the operation the example uses.
The saved query examples also check that every predicate still selects
the intended rows. (#15)

#### Run four complete programs from the README

Copy a complete `Main.lean` to [select a pane](README.md#run-an-example),
fetch a saved query, split and label panes or watch output. Each program
has its own expected result. The installed example checks run each block
with the Git dependency shown in the README. (#16)

#### Find the right call for a running server

The guides show how to [choose a tmux binary](docs/projections.md),
[give a new window a literal name](docs/commands.md#choose-a-session-or-window-name)
and [check the layout after a failed restore](docs/layouts.md#handle-changes-between-reads).
Each links to the declaration used in that step. (#25)

#### Sync site guide links to pinned workflow commit

Update [libtmux.org workflow links](docs/libtmux.org.md#update-the-shared-workflow-pin)
to match the pinned `libtmux/docs` workflow revision. (#30)

#### Update shared docs workflow pin to cross-port selection concepts

Update the [libtmux.org workflow pin](docs/libtmux.org.md#update-the-shared-workflow-pin)
so Lean builds and guide links resolve against the updated `libtmux/docs`
revision with cross-port selection equivalents. (#31)

### Tests

#### Run the package checks with Lean

Run `lean --run scripts/Check.lean` from the checkout to check the package.
The [contributor guide](.github/CONTRIBUTING.md) also shows how to test
a fresh installation and catch a process left behind by a live test. (#5)

#### Check both supported tmux endpoints

Routine CI runs the installed examples on tmux 3.3a and 3.8a and checks
the package without tmux. Use the
[compatibility table](docs/compatibility.md#qualify-the-library) to
select extra releases when testing a version-specific change. (#18)

#### Check mixed tmux versions

A new client can connect to an older daemon. The local
[release checks](scripts/README.md#reproduce-one-release-job) test both
versions independently, including a 3.8a client that must refuse a 3.3
server before creating a session. (#14)
