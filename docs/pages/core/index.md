---
port: lean
route: core
title: tmux client library for Lean
description: tmux client library for Lean. Control tmux, connect to and create servers, navigate sessions, windows, and panes, send keys, watch for changes via control mode, capture pane contents
cards:
  - label: Count active panes
    href: ../guides/getting-started/
    body: Add the Git dependency with Lake and start a private server.
  - label: Select one pane
    href: ../guides/offline/
    body: Handle absence and ambiguity without starting tmux.
  - label: Change a shared pane
    href: ../guides/architecture/
    body: Follow two window links to the same pane and change its title once.
  - label: Examples
    href: ../examples/
    body: Run complete Lean programs and compare their output.
  - label: Compatibility
    href: ../guides/compatibility/
    body: Check which operations a daemon accepts before sending a command.
  - label: API reference
    href: ../reference/
    body: Read the declarations, documentation and proofs exported by Lean.
---

Call [`Connection.snapshot`](../reference/tmux-connection-snapshot/) to
observe a daemon. Filtering, counting and projecting panes read those
captured values. An operation such as
[`setPaneTitle`](../reference/tmux-connection-setpanetitle/) checks the
target again because a pane can disappear after the snapshot.

[Choose an import](../guides/getting-started/) for live automation,
a recorded observation or a proof. The [control guide](../guides/control/)
shows how to watch a pane and release the attached client.
