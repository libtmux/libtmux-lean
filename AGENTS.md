# Agent instructions

## Making changes

- Inspect the branch, remotes and working tree before editing. Preserve
  unrelated changes and symlink targets.
- Keep each change focused. Look for existing conventions and reuse helpers
  before adding files. Keep new declarations private until a caller needs
  them.
- Follow Lean and Lake conventions. Sibling ports can illustrate tmux
  behavior. Verify each claim about this port against its own source and
  checks.
- For a regression, reproduce the failure before fixing it. Run the same
  checks as contributors and report what passed, failed or went untested.
- Send authorized changes to `master` on `origin` at
  `libtmux/libtmux-lean`. Keep the independent `tony` remote fetch-only.

## Guides

- Read [Contributing](.github/CONTRIBUTING.md) for setup, checks, tmux
  isolation and pull requests.
- Read [Writing](.github/WRITING.md) for documentation, examples, comments
  and commit messages.

`CLAUDE.md` is a relative symlink to this file. Edit shared instructions here.
