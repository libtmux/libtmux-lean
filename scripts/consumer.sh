#!/usr/bin/env bash
# Build a fresh downstream executable from a public, immutable Git revision.
set -euo pipefail
revision=$1
[[ $revision =~ ^[a-f0-9]{40}$ ]]
root=$PWD
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR LAKE_HOME LEAN_SYSROOT
cp lean-toolchain "$work/"
cd "$work"
lake new downstream exe
cd downstream
cat >>lakefile.toml <<TOML

[[require]]
name = "libtmux"
git = "https://github.com/libtmux/libtmux-lean.git"
rev = "$revision"
TOML
lake --wfail update
repo=.lake/packages/libtmux
test "$(git -C "$repo" rev-parse HEAD)" = "$revision"
test "$(git -C "$repo" remote get-url origin)" = "https://github.com/libtmux/libtmux-lean.git"
python3 - "$revision" <<'PY'
import json
import sys
from pathlib import Path

dependency, = json.loads(Path("lake-manifest.json").read_text())["packages"]
assert dependency["type"] == "git" and dependency["rev"] == sys.argv[1]
assert dependency["name"] == "libtmux"
print("Installed libtmux", dependency["rev"])
PY
cp "$repo/Examples/Linked.lean" Main.lean
cat >>Main.lean <<'LEAN'

example (s : Selection Pane) (p : PanePred) :
    s.matching p.normalize = s.matching p :=
  Selection.matching_normalize s p
LEAN
sed -i '1a import Tmux.Proofs' Main.lean
lake --wfail build
python3 "$root/scripts/live.py" -- .lake/build/bin/downstream
python3 "$root/scripts/live.py" -- lake env lean --run "$repo/Examples/Query.lean"
python3 "$root/scripts/live.py" -- lake env lean --run "$repo/Examples/Commands.lean"
