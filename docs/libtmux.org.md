# Publish the Lean reference on libtmux.org

The proposed home is `/en/lean/latest/`, with the API under `reference/`.
Neither page is live. The [`Tmux` module](../Tmux.lean) has no public
operations to document yet.

## Prepare the library

The Lean repository owns its public declarations, guides, examples and
[capability claims](compatibility.md#qualify-the-library). Start with a
licensed, installable revision. Require a fresh Lake project to resolve the
exact Git revision of `libtmux` and run an example through `import Tmux`.
An empty import alone cannot establish client behavior.

1. Have the first example create a private server, observe panes, select
   exactly one, issue a command, check the result and clean up through the
   library. Test the displayed source, its output and failure cleanup.
2. Extract public names, declaration kinds, signatures, docstrings, imports
   and source ranges from the compiled Lean modules. Preserve implicit
   arguments, Unicode, constructors and theorems. Keep private helpers and
   generated implementation details out of the reference.
3. Pin documentation tools in a separate Lake project. Keep consumer builds
   independent of [doc-gen4][docgen] and [Verso][verso]. Record the exporter
   version separately from the library revision that defines each symbol.
4. Generate the API data, examples and `capabilities.json` from the same
   clean checkout. Reject stale inputs. Resolve every claimed API and error
   against the reference, even when the manifest passes schema validation.

## Register Lean in the shared site

Follow the [port guide][port-guide] in `libtmux/docs`. Keep registration
and rendering changes in that repository.

- Register `lean` in [`ports.ts`][ports] with package `libtmux`, import `Tmux`,
  repository `libtmux/libtmux-lean`, branch `master` and the versioned Astro
  model renderer. Exclude unpublished products.
- Add a Lake manifest reader to `scripts/lib/manifest-packages.mjs`. Add
  library and source entries in `site/src/lib/port-inventory.ts`. Verify
  source installation before marking the source available. Seed the
  [registry data][registry] with the unpublished state. Omit registry
  links until they work.
- Test the install widget in a fresh Lake project. Its revision substitution
  supplies the quotes, so the template uses `rev = {revision}`. Check the
  resulting TOML and resolved dependency for trunk, tag and preview builds.
- Extend [`PortSlug`][model] and add a Lean adapter. Connect extraction to
  `scripts/gen-api-model.mjs`, navigation, guide staging and search. Check
  that rerunning generation produces identical output.
- Test distinct anchors for `one` and `one?`. The [generic slug function][slug]
  drops the question mark. Preserve a final `?` as `-question` and `!` as
  `-bang` before applying the existing collision fallback. Verify each link
  resolves to the intended declaration and its source at the selected commit.

## Verify a preview before publishing

Build the reference and guides against a single selected library revision.
Inspect the rendered examples, source links, search, version switcher,
canonical URLs and mobile layout. Check internal references and missing
types. Fail the build if the guide, symbol index and compatibility page
disagree about the library revision.

After the shared workflows support Lean, pin the build and deployment calls
in this repository to the same reviewed `libtmux/docs` commit. Keep preview
builds separate from authorized publication. Publish only the selected
`lean/<version>` prefix. Seed the site's version index and verify the
resulting URLs before adding a README badge.

Use `latest` for trunk. Give each release tag an immutable version tree.
Point the default to the newest stable release once one exists. Keep
prereleases and pull request previews out of the stable default.

[port-guide]: https://github.com/libtmux/docs/blob/d4ed64dd6756bfd9c0018e674e702e38ca05a09b/notes/adding-a-port.md
[ports]: https://github.com/libtmux/docs/blob/d4ed64dd6756bfd9c0018e674e702e38ca05a09b/site/src/lib/ports.ts
[registry]: https://github.com/libtmux/docs/blob/d4ed64dd6756bfd9c0018e674e702e38ca05a09b/scripts/gen-registry.mjs#L480-L506
[model]: https://github.com/libtmux/docs/blob/d4ed64dd6756bfd9c0018e674e702e38ca05a09b/packages/api-model/src/model.ts
[slug]: https://github.com/libtmux/docs/blob/d4ed64dd6756bfd9c0018e674e702e38ca05a09b/packages/api-model/src/prose.ts#L77-L84
[docgen]: https://github.com/leanprover/doc-gen4/tree/b3ed25bf7905565f793c47f2a13737d742d96f14
[verso]: https://github.com/leanprover/verso/tree/6674cf83c82a2c260bf5827d44e58f26568f7cbe
