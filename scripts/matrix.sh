#!/usr/bin/env bash
# Run a pinned cell. The optional second argument selects a supported client.
set -euo pipefail
release=$1
cross=()
if [[ -n ${2:-} ]]; then cross+=("$2"); fi
export TMUX=poison TMUX_PANE=poison LIBTMUX_SOCKET=poison
export LIBTMUX_SOCKET_PATH=poison LIBTMUX_SOCKET_NAME=poison
python3 scripts/live.py --expect "$release"
python3 scripts/live.py --expect "$release" -- python3 scripts/replacement.py "${cross[@]}"
if [[ $release != 3.3 ]]; then
    python3 scripts/live.py --expect "$release" -- lake env lean --run Examples/Linked.lean
fi
if [[ $release == 3.3a || $release == 3.8a ]]; then
    python3 scripts/live.py --expect "$release" -- lake env lean --run Examples/Query.lean
    python3 scripts/live.py --expect "$release" -- lake env lean --run Examples/Commands.lean
    python3 scripts/live.py --expect "$release" -- .lake/build/bin/tmuxTests process
fi
