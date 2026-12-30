# Build the Lean reference for libtmux.org

Use the [Lean documentation workflow](../.github/workflows/docs.yml)
to build the guides, examples and API for a single Git revision. A pull
request builds and checks the pages. It has no publishing permissions.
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

Follow the [site commands][commands] to render the pages locally.
Open `/lean/`. Run the full site audit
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
   signature wrapping and copy buttons.

The [page tests][pages] compare the copied files, HTML anchors, Markdown
source ranges and public inventory against the selected library. The
workflow runs them before it can publish. A pull request keeps its pages
for a week as the artifact `docs-lean`. Download it, and compare its
`build-provenance.json` with the revision under review.

## Update the shared workflow pin

Review one public `libtmux/docs` commit containing the Lean adapter.
Pin [the build][build] to its full SHA in the
[workflow](../.github/workflows/docs.yml). Update the shared links
below at the same time. [Check.lean](../scripts/Check.lean) fails on
a branch name or stale links.

## What publishes

A push to `master` publishes the docs at
[libtmux.org/lean](https://libtmux.org/lean/), and so does a `v*`
release tag, so that the install commands name the new release. Both
build the newest `master`. A pull request publishes nothing. To check
another branch without publishing it, run the workflow there:

```console
$ gh workflow run docs.yml --ref BRANCH
```

The site holds one copy of the Lean docs, and each publication replaces
it. The source at each Git tag records what a release contained.

After a publication, check `/lean/build-provenance.json`, canonical URLs,
search and source links. Verify the public destination before adding a
site badge or registry link.

[setup]: https://github.com/libtmux/docs/blob/dfd299261c447a126000ddc68dec57538dd56fbd/.github/CONTRIBUTING.md#rebuild-the-lean-reference-and-the-lake-example
[commands]: https://github.com/libtmux/docs/blob/dfd299261c447a126000ddc68dec57538dd56fbd/scripts/README.md#lean-library-builds
[adapter]: https://github.com/libtmux/docs/blob/dfd299261c447a126000ddc68dec57538dd56fbd/packages/api-model/src/languages/lean.ts
[pages]: https://github.com/libtmux/docs/blob/dfd299261c447a126000ddc68dec57538dd56fbd/site/test/lean-pages.test.ts
[build]: https://github.com/libtmux/docs/blob/dfd299261c447a126000ddc68dec57538dd56fbd/action.yml
