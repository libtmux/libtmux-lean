# Writing

Follow the [libtmux writing guide][org] for voice, Markdown and reviews.
See [Contributing](CONTRIBUTING.md) for setup and checks.

## Write for Lean users

- Start with the reader's task. Use tmux's terms for servers, sessions,
  windows and panes. Write `tmux` in lowercase. Use Lean, Lake and Elan for
  the tools and backticks for commands, package names, modules and identifiers.
- Distinguish the Lake package name from the modules a caller imports. Show
  only imports and declarations verified in this port.
- Put runnable examples in `lean` fences, starting with their imports.
  Explain the result a caller sees, how errors surface and who owns any
  resources. Show cleanup for examples that start a server.
- Give each shell command its own `console` fence with a `$ ` prompt. Keep
  setup commands separate from Lean code.
- Use `/-- ... -/` to document a declaration and `/-! ... -/` to introduce
  a module. Reserve inline comments for constraints the types leave implicit,
  such as tmux protocol ordering and resource lifetimes.

## Write package READMEs

Keep the root and published package READMEs short. Use the logo where
applicable, a title, badges and a one-sentence summary. Link CI and the
license when available. Add registry and libtmux.org badges only after the
destinations serve this package.

Use task headings. For each example, link the API name to its reference
and explain its job. Show the source CI executes, starting with imports,
then the result and a guide link. Have the example create and remove its
private tmux server through the library. Cover queries, plans, batches and
control mode when the package offers them.

Keep paragraphs to three lines. State minimum versions and link published
packages to their source, reference, registry and changelog where available.
Close with omissions and support status. Keep proposed features, toolchain
patches, build details and CI matrices in contributor or design documents.

## Describe the change

Use a short imperative subject with a scope and type, such as
`Lake(build): Pin the Lean toolchain`. Explain the reason under `why:` and
list the changes under `what:`. Keep each commit focused on one subject.
Follow the [organization's commit and pull request conventions][commits].

[org]: https://github.com/libtmux/.github/blob/main/WRITING.md
[commits]: https://github.com/libtmux/.github/blob/main/WRITING.md#commits-and-pull-requests
