#!/usr/bin/env bash
# Build the exact upstream commit in a new directory. No system installation.
set -euo pipefail
release=$1
dest=$2
commit=$(awk -v version="$release" '$1 == version {print $2}' scripts/tmux-versions.txt)
[[ $commit =~ ^[a-f0-9]{40}$ ]]
mkdir -m 700 "$dest"
git init -q "$dest"
git -C "$dest" fetch -q --depth 1 https://github.com/tmux/tmux.git "$commit"
git -C "$dest" checkout -q --detach FETCH_HEAD
test "$(git -C "$dest" rev-parse HEAD)" = "$commit"
cd "$dest"
sh autogen.sh
./configure --disable-utf8proc
make -j3
test "$(./tmux -V)" = "tmux $release"
./tmux -V
