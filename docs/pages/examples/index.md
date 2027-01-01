---
port: lean
route: examples
title: Lean examples
description: Run twelve complete Lean programs and compare their output, from offline filtering to control mode and cleanup.
sidebar:
  group: Examples
  label: Overview
  order: 1
---

Follow [Install with Lake](../guides/getting-started/) to set up Lean
4.37.0. Each guide includes a complete program and its expected output.
For live examples, use Linux or macOS with stable tmux 3.3a or later. The
programs that create a private server stop it before returning. The
borrower in the projection example leaves that responsibility to the owner.

| Program | What to check |
| --- | --- |
| [`First.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/First.lean) | [Count active panes in a new server](../guides/getting-started/) |
| [`Offline.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Offline.lean) | [Handle zero, one and many matches without tmux](../guides/offline/) |
| [`Linked.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Linked.lean) | [Change one title across two sessions and detect removal](../guides/architecture/) |
| [`Query.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Query.lean) | [Save a typed query and fetch fresh results](../guides/queries/) |
| [`Commands.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Commands.lean) | [Send input after a split and verify two titles](../guides/commands/) |
| [`Program.lean`](https://github.com/libtmux/libtmux-lean/blob/cafe05cf7c55901da39ccfab53bc07d6885b7658/Examples/Program.lean) | [Run a program, read its exit status and stop a second one](../guides/commands/#run-a-program-and-read-its-exit-status) |
| [`Projection.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Projection.lean) | [Decode pane sizes on a borrowed connection](../guides/projections/) |
| [`Cancel.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Cancel.lean) | [Inspect the result of cancellation](../guides/cancel/) |
| [`Control.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Control.lean) | [Compare polling with an attached client](../guides/control/) |
| [`Layout.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Layout.lean) | [Restore a layout after checking its pane IDs](../guides/layouts/) |
| [`Proofs.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Proofs.lean) | [Check a theorem and decode a title without tmux](../guides/proofs/) |
| [`Workspace.lean`](https://github.com/libtmux/libtmux-lean/blob/6285b47a678fe6dbbae54d72684d10f2a638f1c4/Examples/Workspace.lean) | [Reuse a session and window, then run one command over two transports](../guides/cheatsheet/) |
