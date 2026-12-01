# Lake Ohrid R01 chart and observation supports

The selected Lake Ohrid tephra workbook identifies the position of each
isochrone in metres composite depth. The station and datum in the DEEP
diatom publication tie its count column to the same composite core. The
tephra OH-DP-2669 and the focal count have different sample supports,
266.93491999999998 mcd and 267.44 mcd respectively. The count lies at the
unique nearest original census depth and is 0.50508000000002 m deeper.
[Tephra workbook](https://doi.org/10.26022/IEDA/112007) ·
[Original planktic diatom census](https://doi.org/10.1594/PANGAEA.934402) ·
[Census sampling paper](https://doi.org/10.1016/j.quascirev.2021.107046)

The archived forecast requests place a single mask at each target.
They both retain 21 common context occurrences at the same heights.
The chart maps positive-down metres to the negative-mcd heights supplied
to the producer. Lean checks that both frozen target heights lie between
the same fit isochrones and that their observed single-precision encodings
preserve their order, with less than 20 μm error at either target. This
error bound covers coordinate encoding. Fit calibration, survey geometry
and sampled depth uncertainty retain their own premises.

The dating role identifies the younger/older bracket from the named
laboratory fit observations and selects the external Montalbano Jonico V5
laboratory measurements for the DEEP tephra. The science requires a valid
glass correlation and a separate eruption-to-deposition warrant. The
count role names *Aulacoseira granulata* and its own DEEP sample support.
The record carries the conversion from ka to Ma, with a 100 ka checkpoint
grid step, while retaining the dated estimates and their original error
conventions. The proof uses only the reserve supports and publication headers. [DEEP glass source](https://doi.org/10.1594/PANGAEA.902219) ·
[External V5 laboratory source](https://doi.org/10.1594/PANGAEA.901053)

## Replay

From GeoLean, regenerate the Lean source from the source files named in
`provenance/onestrata-r01/lake-ohrid/source-selection.json`, the checkpoint's
original configuration and vocabulary, and the producer stage that supplies
`sealed/forecast-inputs.json` and both observed forecast records. The
renderer checks exact bytes before extracting the limited source fields.

```bash
chart=release/formal-handoffs/GL-PILOT-ONESTRATA-R01/lake-ohrid-chart
scratch=$(mktemp -d)
python3 tools/replay_onestrata_ohrid_chart.py /path/to/source-files \
  /path/to/checkpoint /path/to/producer-stage "$scratch/LakeOhridChart.lean"
cmp "$scratch/LakeOhridChart.lean" "$chart/LakeOhridChart.lean"
```

Stage the source and runner on the approved Linux guest. Run
`sudo -n unshare --net runuser -u "$(id -un)" -- bash replay-approved-linux.sh .`
from that stage. The runner checks its bundle and compiler and emits the
compiled object, direct import hashes and named axiom audit.
