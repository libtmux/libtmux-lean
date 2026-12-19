# Writing for Lean users

A reader should be able to choose a pane, issue one command and explain
what happens if the pane disappears. Start with that task. Use the
[organization guide][org] for shared voice, Markdown and review conventions.
Use [Contributing](CONTRIBUTING.md) for setup and commands.

## Write a recipe

Name the result in the heading. State the minimum stable tmux version,
whether the example needs a server and who owns it. Start at a checkout or
a new Lake project. Make that choice explicit before the first command.

For an example that mutates a pane, answer these questions in the text.

1. **What did we observe?** State the scope, order and identity unit.
   [One pane can appear twice](../docs/architecture.md#select-one-pane).
   The indexed placement belongs to the session. The pane belongs to the
   window.
2. **When does IO run?** [`Selection.filter`](../Tmux/Model.lean) reuses
   captured values. [`Query.fetch`](../Tmux/Connection.lean) reads a fresh
   graph. State subprocess costs when an operation can repeat a read.
3. **What result is enough?** A first row, a required singleton and an
   optional singleton have
   [different failure modes](../docs/architecture.md#choose-a-cardinality-rule).
   Show what the caller can do with each error.
4. **What could already have happened?** A split can succeed before a send
   fails. Show how to
   [keep the created ID](../docs/commands.md#keep-the-successful-part). Tell the
   reader how to observe the outcome of a cancelled command.
5. **What remains after return?** Distinguish the lifetime of a borrowed
   daemon, an owned server, an immutable snapshot and an effectful target.
   Include both success and failure cleanup.

Prefer concrete observations. For example, “The second fetch prints
`wide`” gives a reader a result to compare. “The query works” leaves
the reader guessing.

## Keep examples executable

Write a complete Lean program in [`Examples/`](../Examples). Give it the
imports a consumer needs, a module introduction and a documented `main`.
Use the public API. Keep live examples self-contained with
[`withPrivateServer`](../Tmux/Internal/Engine.lean) and deterministic pane
programs. Avoid depending on a login shell or a user's configuration.

Put its exact stdout in a neighboring `.expected` file, including the last
newline. The supervisor prints a separate identification line.
[Live.lean](../scripts/Live.lean) discovers each example directly in the
checkout and again inside the installed Git dependency. Keep examples at
the top level of `Examples/` and exercise negative cases in
[the test driver](../Tests/Main.lean).

Place `<!-- example Examples/First.lean -->` above its `lean` fence and
`<!-- example Examples/First.expected -->` above its `text` fence, changing
the paths for your example. Keep each marker and its opening fence on
consecutive lines. Follow [the README](../README.md) for placement.

From the repository root, generate the two blocks and review the diff.

```console
$ lean --run scripts/Documentation.lean --write
```

Then [run the example](../scripts/README.md#run-live-tests). Use one
`console` fence per shell command with a `$ ` prompt. Keep explanations
outside the fence. Wrap displayed commands and example code at 80 columns.
Wrap repository Markdown prose near 80. Do not hard-wrap GitHub release notes,
issues, pull requests or comments, where GitHub renders single newlines as line
breaks; keep each prose paragraph and list item on one line there. Use American
spelling and sentence case.

## Structure the README

Open with the project name, CI and license badges, the package and its
imports. State the minimum stable tmux version before setup. Keep one
`toml` dependency block pinned to a public Git commit. The site's
installation widget uses the revision selected by the documentation build.

Start each task heading with a link to the API. Follow it with what
the call does. Show selection, a saved query, a dependent plan, a batch
and control mode.

Two tasks may share a program when one uses the other's result. Start
each `lean` block with its imports. Follow it with exactly one `text` block
containing the expected output, then a short note linking to the guide.

[Run every program](../scripts/README.md#check-a-consumer) with the
README's dependency before changing the pin. Close with the support
status and exclusions. List only packages a reader can obtain today.
Link to the registry and published reference once they are available.

## Write a changelog entry

In the [changelog](../CHANGELOG.md), put new entries under `Unreleased`.
Name the task or failure a caller will recognize. Describe the result,
any version boundary and how to try it. Link to a guide or runnable example
and end the entry with the pull request number in parentheses.

Use the [documentation check](../scripts/README.md#check-the-documentation)
to follow local links. Open external destinations separately. Leave dates
and version numbers for the release. When copying changelog entries into GitHub
release notes, unwrap hard-wrapped paragraphs and list items to one line each.

A final release entry explains the complete net user-facing delta since the
previous final release, excluding prereleases (`alpha`, `beta`, `rc`). Fold
intervening prerelease changes under the final release heading, remove
superseded prerelease headings, drop prerelease-only churn, and never write a
promotion stub. See
[`libtmux/.github` `WRITING.md`](https://github.com/libtmux/.github/blob/main/WRITING.md#changelog-and-release-notes).

## Check the meaning of saved queries

In the [saved query guide](../docs/queries.md#exchange-version-1-requests),
write one complete JSON request and keep each inline predicate array on
one line. Update the typed expectations in [Tests/Query.lean](../Tests/Query.lean)
and run [the documentation checks](../scripts/README.md#check-the-documentation).
A syntactically valid change can reverse the meaning of a predicate.

## Link to the next action

- Link the first use of a public name to its reference. Until a reference
  is published, link to the defining Lean file. Use the declaration's
  actual namespace, including a final `?` or `!`. Give each name its own
  link. For example, [`ScopeReport.result`](../Tmux/Internal/Engine.lean)
  and [`Control.Report.result`](../Tmux/Control/Channel.lean) have
  different owners and failure modes. Follow each link in the rendered
  guide and check the signature against the example.
- Link each recipe to the next decision. A reader who loses a reply needs
  the section on recovering the result.
- Use relative paths to tracked files and explicit heading fragments in
  this checkout. Keep destinations on one line. Use reference labels for
  long URLs. Cite upstream code at a tag or a full commit.
- Keep the root [README](../README.md) short. Put installation, a working
  result, task links and support status there. Put the matrix in
  [Compatibility](../docs/compatibility.md) and the site handoff in
  [the publication guide](../docs/libtmux.org.md).
- Link badges only to working destinations. Omit registry and documentation
  badges until those services actually serve this package.

## Document Lean code

Introduce each module with `/-! ... -/` after its imports and before the
first declaration or example. Explain what the reader can obtain there.
Keep section comments beside the code they explain.

Put `/-- ... -/` before each declaration, including
private helpers, script entry points, test functions, constructors and
fields. State the behavior that the type leaves implicit.

For records, specify units, defaults that change behavior and the meaning
of absence. For example, `none` can mean that a local option has no override.
An explicitly empty string is a value. For parsers, identify the byte unit,
accepted domain and failure location.

The [Lake options](../lakefile.toml) enable Verso in documentation comments.
Use the roles below in Lean source. See
[the selection implementation](../Tmux/Model.lean) and
[Lean's documentation syntax][docstrings].

| Intent | Source inside a docstring | Check |
| --- | --- | --- |
| Related declaration | `` {name}`Selection.one?` `` | Lean resolves the declaration. |
| Lean expression | `` {lean}`some ""` `` | Lean elaborates the term. |
| Literal flag | `` {lit}`-J` `` | The flag appears as written. |

Use a qualified name when a short name is ambiguous. Use `{lit}` only for
literal content. Fix a broken Lean link by finding the right declaration.
The [diagnostic checks](../scripts/Check.lean) include a misspelled name.

Document what a theorem quantifies over and what it assumes. For example,
the [normalization proof](../Tmux/Proofs/Query.lean) holds on a fixed graph.
A later read can see a different graph. Describe independent native
conformance cases alongside claims about the wire format.

Use `--` for an invariant a maintainer could otherwise lose. Explain why
the [probe](../Tmux/Internal/Engine.lean) expects a failure or why the
[decoder](../Tmux/Protocol.lean) accepts a newline in a payload. Remove
line-by-line narration, commented code and temporary review notes.

Follow [Std style][style]. Indent bodies by two spaces and continued
declaration headers by four. Keep source within 100 characters, use LF,
end with a newline and remove trailing whitespace. The project checks
these mechanical rules. Review identifiers, indentation and term layout
by hand.

## Document tests and scripts

Explain the bug a test would catch. Check a failure by category and, where
important, the diagnostic. [`#guard_msgs`](../Tests/Diagnostics.lean)
checks that a caller sees the wrong field or ID. For live tests, record
the operation's effect independently and check cleanup after failure.

Every file under [`scripts/`](../scripts/README.md) needs a guide entry
linking to its source. Include the working directory, prerequisites,
arguments, environment variables, output, failure interpretation and any
files or processes it creates. Document internal modes at the supported
entry point. Keep helper programs out of the library's import graph.

## Review from a fresh checkout

- Run [the offline checks](../scripts/README.md#check-the-package-offline).
  Confirm that a missing docstring, wrong field and failing assertion
  each fail for their own reason.
- Follow a recipe without using the author's shell history or existing
  server. Compare the actual stdout with the guide. Repeat with a
  [fresh Git dependency](../scripts/README.md#check-a-consumer).
- Exercise the smallest counterexample to each claim. Try zero and two
  matches, a renamed window, a discarded reference, an older daemon and
  cancellation after dispatch. Check the state left behind.
- Follow local links and open external citations. For a site change,
  inspect headings, signatures, code blocks, distinct `one` and `one?`
  anchors, source ranges and the rendered Lake revision on a narrow screen.
  Check that qualified names stay legible. When a table splits a method
  name across lines, try a short list organized by the caller's task.
- Give the change a scoped imperative subject, such as
  `Docs(test): Check every example's output`. Explain the reason under
  `why:` and the observable changes under `what:`. Follow the
  [commit and pull request conventions][commits] and
  [contribution policy][policy].

[org]: https://github.com/libtmux/.github/blob/main/WRITING.md
[commits]: https://github.com/libtmux/.github/blob/main/WRITING.md#commits-and-pull-requests
[policy]: https://github.com/libtmux/.github/blob/main/AI_POLICY.md
[style]: https://github.com/leanprover/lean4/blob/v4.36.0/doc/std/style.md
[docstrings]: https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/DocString/Syntax.lean
