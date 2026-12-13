#!/usr/bin/env bash
# Offline package checks. Run at the repository root with the pinned Lake.
set -euo pipefail

test -L CLAUDE.md
test "$(readlink CLAUDE.md)" = AGENTS.md
test -f CLAUDE.md
version=$(awk '$1 == "lean" {print $2}' .tool-versions)
test -n "$version"
test "$(cat lean-toolchain)" = "leanprover/lean4:v$version"
lake env lean --version
lake --wfail update
git diff --exit-code -- lake-manifest.json lean-toolchain
lake check-build
lake --wfail build
mapfile -t modules < <(find Tmux -name '*.lean' | LC_ALL=C sort | sed 's/\.lean$//;s|/|.|g')
modules=(Tmux "${modules[@]}")
lake --wfail build "${modules[@]/#/+}" tmuxTests
lake --wfail shake --keep-public
lake --wfail lint --builtin-only --linters=.missingDocs
lake --wfail lint --builtin-only --linters=.missingDocs "${modules[@]}"
lake check-test
lake --wfail test

negative() {
    local expected=$1
    shift
    local output
    if output=$("$@" 2>&1); then
        echo "Expected a failure containing $expected" >&2
        exit 1
    fi
    if ! grep -Fq "$expected" <<<"$output"; then
        printf 'Unexpected diagnostic\n%s\n' "$output" >&2
        exit 1
    fi
    echo "Confirmed failure with $expected"
}

negative 'assertion failed: deliberate failure' lake test -- fail
negative 'missing doc string for public def undocumented' \
    lake env lean --stdin -Dlinter.missingDocs=true -DwarningAsError=true <<'LEAN'
module
public import Tmux.Pure
public def undocumented : Nat := 42
LEAN
negative 'Type mismatch' lake env lean --stdin <<'LEAN'
import Tmux.Pure
example (w : Tmux.WindowId) : Tmux.PaneId := w
LEAN
negative 'Application type mismatch' lake env lean --stdin <<'LEAN'
import Tmux.Pure
#check Tmux.PanePred.textPrefix Tmux.PaneField.width "100"
LEAN
lake env lean -DwarningAsError=true scripts/Axioms.lean
lake env lean --run scripts/Capabilities.lean --check capabilities.json
changed=$(mktemp)
trap 'rm -f -- "$changed"' EXIT
sed 's/"handling": "refuse"/"handling": "repair"/' capabilities.json >"$changed"
negative 'capabilities differ' lake env lean --run scripts/Capabilities.lean --check "$changed"
lean --run scripts/RemoveGuards.lean
lake env lean --stdin -DwarningAsError=true <<'LEAN'
import Tmux
#check Tmux.Connection
LEAN
for recipe in Examples/*.lean; do
    lake env lean -DwarningAsError=true "$recipe"
done
git diff --check
