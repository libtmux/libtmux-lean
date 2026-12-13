# Changelog

## Unreleased

### What's new

#### Import `Tmux` from Lake

A Lean project can depend on `libtmux` and compile `import Tmux`.
The initial module establishes the package name and build target.
The [design guide](docs/architecture.md) explains how to count a pane
once when two sessions share its window. (#1)
