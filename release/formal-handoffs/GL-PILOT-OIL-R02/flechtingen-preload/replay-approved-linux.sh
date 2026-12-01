#!/bin/sh
set -eu

bundle=$(realpath "$1")
output=$(realpath -m "$2")
packet=release/formal-handoffs/GL-PILOT-OIL-R02/flechtingen-preload
decimal=lean/GeoLean/Proof/OneStrataDecimal.lean
compiler="$bundle/data/toolchain/bin/lean"
check() { printf '%s  %s\n' "$1" "$2" | sha256sum -c -; }
check 920bb2d432956ea62bb7d2f8c0378b9d5409ce46dd00d2d3ab703ff65fc710c6 "$bundle/manifest.json"
check e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b "$compiler"

mkdir "$output"
mkdir -p "$output/$packet" "$output/lean/GeoLean/Proof" "$output/imports/GeoLean/Proof"
cp "$decimal" "$output/$decimal"
cp "$packet/ObservedAperture.lean" "$packet/aperture-low.txt" "$packet/aperture-high.txt" \
    "$packet/closure-maximum.txt" "$output/$packet/"
cp -as "$bundle/data/project/.lake/build/lib/lean/GeoLean/." "$output/imports/GeoLean"
cd "$output"

LEAN_PATH="$output/imports:$bundle/data/project/.lake/build/lib/lean"
for package in "$bundle"/data/project/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
export LEAN_PATH
"$compiler" -o imports/GeoLean/Proof/OneStrataDecimal.olean "$decimal" > decimal.log 2>&1
"$compiler" -o ObservedAperture.olean "$packet/ObservedAperture.lean" > proof.log 2>&1
cat proof.log
sha256sum imports/GeoLean/Proof/OneStrataDecimal.olean ObservedAperture.olean proof.log
