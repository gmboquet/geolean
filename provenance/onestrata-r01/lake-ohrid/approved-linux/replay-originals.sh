#!/bin/sh
set -eu

bundle=$(realpath "$1")
output=$(realpath -m "$2")
packet=provenance/onestrata-r01/lake-ohrid
compiler="$bundle/data/toolchain/bin/lean"
check() { printf '%s  %s\n' "$1" "$2" | sha256sum -c -; }
check 920bb2d432956ea62bb7d2f8c0378b9d5409ce46dd00d2d3ab703ff65fc710c6 "$bundle/manifest.json"
check e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b "$compiler"

mkdir "$output"
mkdir -p "$output/$packet/released" "$output/lean/GeoLean/Proof" "$output/lean/GeoLean/Scientific" "$output/imports/GeoLean"
cp -as "$bundle/data/project/.lake/build/lib/lean/GeoLean/." "$output/imports/GeoLean"
mkdir -p "$output/imports/GeoLean/OneStrata/R01"
cp "$packet/source-selection.json" "$packet/fit-control-observations.json" \
    "$packet/OhridFitReference.lean" "$packet/OhridStudyCustody.lean" "$output/$packet/"
cp "$packet/released/OhridReleaseOriginals.lean" "$packet/released/OhridRelease.lean" "$output/$packet/released/"
cp lean/GeoLean/Proof/OneStrataDecimal.lean "$output/lean/GeoLean/Proof/"
cp lean/GeoLean/Scientific/ForecastChronology.lean "$output/lean/GeoLean/Scientific/"
cd "$output"

LEAN_PATH="$output/imports:$bundle/data/project/.lake/build/lib/lean"
for package in "$bundle"/data/project/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$package"
done
export LEAN_PATH
run() { "$compiler" --tstack=65536 -o "$1" "$2" > "$3" 2>&1 || { cat "$3" >&2; return 1; }; }

decimal=imports/GeoLean/Proof/OneStrataDecimal.olean
if [ ! -e "$decimal" ]; then
    run "$decimal" lean/GeoLean/Proof/OneStrataDecimal.lean decimal-axioms.log
fi
check 97692f4582e80817a27445175169bff6ee76253d471ead1a28f55fa9e023680c "$decimal"
chronology=imports/GeoLean/Scientific/ForecastChronology.olean
if [ ! -e "$chronology" ]; then
    run "$chronology" lean/GeoLean/Scientific/ForecastChronology.lean chronology-axioms.log
fi
check db9e25639588c06d3f0e41d8a9926a957e5c7017f3c1944657397e43852faba4 "$chronology"

run imports/GeoLean/OneStrata/R01/OhridReleaseOriginals.olean "$packet/released/OhridReleaseOriginals.lean" release-originals.log
run OhridFitReference.olean "$packet/OhridFitReference.lean" fit-reference-axioms.log
run OhridRelease.olean "$packet/released/OhridRelease.lean" release-axioms.log
run OhridStudyCustody.olean "$packet/OhridStudyCustody.lean" custody-axioms.log
cat fit-reference-axioms.log release-axioms.log custody-axioms.log
sha256sum OhridFitReference.olean OhridRelease.olean OhridStudyCustody.olean
