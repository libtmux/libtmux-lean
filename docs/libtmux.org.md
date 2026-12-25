# Build the Lean reference for libtmux.org

Use the [Lean documentation workflow](../.github/workflows/docs.yml)
to build the guides, examples and API for a single Git revision. A pull
request produces a downloadable tree. It has no publishing permissions.
Readers can [install the library from Git](../README.md#install-from-git)
while hosting and registry publication are pending.

## Check a local change

Start with a clean checkout on Unix (Linux for supervised leak checks).
Follow the
[Lean setup](../.github/CONTRIBUTING.md#set-up-lean) and run the
[offline checks](../scripts/README.md#check-the-package-offline).
Verify [the linked-window program](architecture.md#select-one-pane) in
a [new Lake project](../scripts/README.md#check-a-consumer) on the oldest
and newest [tested daemons](compatibility.md#qualify-the-library).

Use [the exporter](../scripts/README.md#export-the-lean-reference) to
check the library and extract `.lake/lean-api.json`. A second extraction
must match the first byte for byte. A failure leaves the selected
revision unverified. Fix stale documentation or a mismatched checkout
before regenerating the artifact.

The [shared setup][setup] uses separate checkouts for two inputs.

| Input | What it controls |
| --- | --- |
| Library | The Lake dependency, declarations, source links, guides, examples and [operation gates](../capabilities.json) |
| Exporter | The [compiler query](../docbuild/Export.lean) and [artifact writer](../scripts/Reference.lean) |

The revisions can coincide. An exporter update alone must leave the
reader's dependency unchanged. The [site adapter][adapter] checks the
compiler output before [the builder][build] renders a page. The package
has no runtime dependency on the site or its tooling.

## Inspect what readers get

Follow the [site commands][commands] to render one version locally.
Open `/en/lean/latest/` for a trunk build. Run the full site audit
before relying on search or links to another port.

1. Copy the Lake requirement from the getting-started guide. The
   `rev` value has one pair of quotes. Compare the resolved commit in
   `lake-manifest.json` with the revision in the source links.
2. Copy all three files from the homepage to an empty directory and
   follow the displayed commands. Expect `3 appearances, 2 panes, 1 title change, stale target refused`.
   The [program](../Examples/Linked.lean) owns the private server and
   stops it on exit.
3. Open `reference/tmux-selection-one/` and
   `reference/tmux-selection-one-question/`. Compare the two return
   types, then follow the declaration links to
   [the source](../Tmux/Model.lean). Check the same names in search
   and the Markdown views.
4. Check the [guide to proofs](proofs.md), [cancellation](cancel.md)
   and [control mode](control.md) on a narrow screen. Inspect the
   signature wrapping, copy buttons and version switcher.

The [page tests][pages] compare the copied files, HTML anchors, Markdown
source ranges and public inventory against the selected library. The
workflow uploads `docs-lean-<version>` and a separate
`docs-lean-<version>-publication` descriptor. Download both from the
same run and compare the revision and artifact digest before review.

## Update the shared workflow pin

Review one public `libtmux/docs` commit containing the Lean adapter.
Pin [the build][build] and [the publisher][publisher] to its full SHA
in the [caller](../.github/workflows/docs.yml). Update the shared
links below at the same time. [Check.lean](../scripts/Check.lean)
fails on a branch name, mismatched pins or stale links.

## Publication is a separate decision

Pull requests and ordinary pushes cannot publish. The manual workflow
defaults to building only. Keep `publish` off while reviewing a tree.
An authorized publication requires a manual dispatch from `master`,
a successful build, the `docs` environment and a role scoped to the
selected `lean/<version>` tree. Only that job requests an identity token.

Follow the [version policy][versions]. Use `latest` for trunk. The
newest stable release becomes canonical once it exists. Preserve an
immutable tree for each tag. A prerelease may supply `next`, which
must resolve to its immutable tag. A backport keeps its own version.

After an approved publication, check `manifest/lean.json`, the merged
version selector, canonical URLs, search and source links. Verify the
public destination before adding a site badge or registry link.

[setup]: https://github.com/libtmux/docs/blob/73f3e5c0da8d5de839f9e0be1a61a643d409e1ff/.github/CONTRIBUTING.md#rebuild-the-lean-reference-and-the-lake-example
[commands]: https://github.com/libtmux/docs/blob/73f3e5c0da8d5de839f9e0be1a61a643d409e1ff/scripts/README.md#lean-library-builds
[adapter]: https://github.com/libtmux/docs/blob/73f3e5c0da8d5de839f9e0be1a61a643d409e1ff/packages/api-model/src/languages/lean.ts
[pages]: https://github.com/libtmux/docs/blob/73f3e5c0da8d5de839f9e0be1a61a643d409e1ff/site/test/lean-pages.test.ts
[build]: https://github.com/libtmux/docs/blob/73f3e5c0da8d5de839f9e0be1a61a643d409e1ff/.github/workflows/port-docs.yml
[publisher]: https://github.com/libtmux/docs/blob/73f3e5c0da8d5de839f9e0be1a61a643d409e1ff/.github/workflows/reusable-deploy.yml
[versions]: https://github.com/libtmux/docs/blob/73f3e5c0da8d5de839f9e0be1a61a643d409e1ff/scripts/publish-plan.mjs
