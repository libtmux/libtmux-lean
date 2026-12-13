<!-- libtmux-logo -->
<div align="center">
  <picture>
    <source srcset="assets/logo.svg" type="image/svg+xml">
    <img src="assets/logo-512.png" width="128" height="128" alt="libtmux for Lean">
  </picture>
</div>
<!-- /libtmux-logo -->

<h1 align="center">libtmux for Lean</h1>

The [Lake package](lakefile.toml) `libtmux` builds an empty [`Tmux`](Tmux.lean)
module. You can import it in Lean 4. The package has no tmux client API yet.

The [design proposal](docs/architecture.md) explains how callers would
select panes and issue commands.

See [Contributing](.github/CONTRIBUTING.md) to build and check the package.
The [asset inventory](assets/source.json) records the shared logo revision
and checksums for the icons and sharing cards.
