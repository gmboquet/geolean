#!/bin/bash
set -euo pipefail
stage=$(cd "$1" && pwd)
bundle=/var/tmp/geolean-linux-handoff/restored/bundle
compiler="$bundle/data/toolchain/bin/lean"
project="$bundle/data/project"
cd "$stage"
printf '%s  %s\n' \
    920bb2d432956ea62bb7d2f8c0378b9d5409ce46dd00d2d3ab703ff65fc710c6 "$bundle/manifest.json" \
    e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b "$compiler" | sha256sum -c
test "$(ip -o link show | cut -d: -f2)" = " lo"
uname -sm
"$compiler" --version
export LEAN_PATH="$project/.lake/build/lib/lean"
for package in "$project"/.lake/packages/*; do
    exports="$package/.lake/build/lib/lean"
    if [ -d "$exports" ]; then
        LEAN_PATH="$LEAN_PATH:$exports"
    fi
done
time -p "$compiler" -j 1 --tstack=65536 -M 4096 --root=. \
    -o LakeOhridChart.olean LakeOhridChart.lean
"$compiler" --deps LakeOhridChart.lean | while IFS= read -r dependency; do
    sha256sum "$dependency"
done
sha256sum LakeOhridChart.lean LakeOhridChart.olean
