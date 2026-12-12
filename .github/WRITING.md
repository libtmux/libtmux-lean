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

## Describe the change

Use a short imperative subject with a scope and type, such as
`Lake(build): Pin the Lean toolchain`. Explain the reason under `why:` and
list the changes under `what:`. Keep each commit focused on one subject.
Follow the [organization's commit and pull request conventions][commits].

[org]: https://github.com/libtmux/.github/blob/main/WRITING.md
[commits]: https://github.com/libtmux/.github/blob/main/WRITING.md#commits-and-pull-requests
