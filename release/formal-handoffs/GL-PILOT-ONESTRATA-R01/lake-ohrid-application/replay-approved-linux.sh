#!/bin/bash
set -euo pipefail
cd "$1"
stage=$(pwd)
bundle=/var/tmp/geolean-linux-handoff/restored/bundle
compiler="$bundle/data/toolchain/bin/lean"
project="$bundle/data/project"
printf '%s  %s\n' \
  920bb2d432956ea62bb7d2f8c0378b9d5409ce46dd00d2d3ab703ff65fc710c6 "$bundle/manifest.json" \
  e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b "$compiler" | sha256sum -c
test "$(ip -o link show | cut -d: -f2)" = " lo"
"$compiler" --version
sha256sum -c evaluated-imports.sha256
populate_imports() {
  local approved="$1" staged="$2" entry member
  for entry in "$approved"/*; do
    member="$staged/${entry##*/}"
    if [ ! -e "$member" ]; then
      ln -s "$entry" "$member"
    elif [ -d "$entry" ] && [ -d "$member" ] && [ ! -L "$member" ]; then
      populate_imports "$entry" "$member"
    fi
  done
}
populate_imports "$project/.lake/build/lib/lean/GeoLean" "$stage/imports/GeoLean"
export LEAN_PATH="$stage/imports:$project/.lake/build/lib/lean"
for package in "$project"/.lake/packages/*; do
  if [ -d "$package/.lake/build/lib/lean" ]; then
    LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
  fi
done
time -p "$compiler" -j 1 --tstack=65536 -M 4096 --root=. -o OhridApplication.olean OhridApplication.lean
sha256sum OhridApplication.lean OhridApplication.olean
