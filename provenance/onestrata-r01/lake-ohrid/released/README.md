# Lake Ohrid historical blind comparison

The two forecast arms and the focal-count rule were committed before the
reserved V5 crystal ages and the reserved census counts were decoded. The
original PANGAEA exports in this directory retain their attribution and
CC BY 4.0 terms. The fit and producer stages used redacted source projections
and the two selected fit dates. The round-trip depth check keeps the V5
isochrone and the separate census at their own sample coordinates. [V5 raw laboratory data](https://doi.org/10.1594/PANGAEA.901053) · [DEEP census](https://doi.org/10.1594/PANGAEA.934402)

The frozen all-crystal reduction gives **716.742 ka** and an outward
analytical sensitivity radius of **1.792 ka**, with MSWD 2.271. The study
authors report **716.2 ± 5.4 ka**, MSWD 0.8, using their published reduction
and calibration. They independently reprocessed the correlated Sulmona
sample at **715.02 ± 5.4 ka**. All three bands lie within the nominal
0.7–0.8 Ma checkpoint cell. The all-crystal sensitivity and the authors'
calibrated interval remain distinct. [Wagner et al. author manuscript, chronology methods](https://nora.nerc.ac.uk/id/eprint/525021/1/Wagner%20et%20al%20Ohrid%20MS2.pdf#page=24)

On the all-crystal band, the two arms using identical laboratory fit inputs
assigned 1.0710% probability with checkpoint occurrence factors and 1.0439%
with neutral occurrence factors under the frozen uniform-within-cell convention.
The raw checkpoint assigned approximately `9.21e-26` probability. For comparison,
the separate affine interpolation places 3.584% in the band after coarsening
to the checkpoint grid, and 61.46% under the uncoarsened analytical-error
model. The nominal ranking within a cell depends on the uniform-within-cell
assumption. The recorded cell bounds retain the uncertainty about where
mass lies inside that cell.

The reserved fossil sample contains zero focal valves among 77 reported
planktic valves. The 68 fit samples between the dating controls contain
zero focal valves among 17,260 reported planktic valves. Both arms use the
same frozen probability `1/17262`. The score difference is exactly zero.
This endpoint does not identify an age-dependent focal response. The
reported planktic denominator applies only to the selected counting protocol.

The remaining empirical premises include calibration harmonization,
tephra-to-deposition transfer, checkpoint exposure and applicability beyond
this single historical core. This record supplies the original held date and
count roles for the exact GeoLean candidate replay.

## Reproduce the original checks

From the GeoLean checkout, use the original byte projections and the approved
Linux environment. Run the kernel command in an isolated network namespace.

```sh
packet=provenance/onestrata-r01/lake-ohrid
python3 -B tools/render_onestrata_ohrid_release.py --output /tmp/ohrid-release.lean
cmp /tmp/ohrid-release.lean "$packet/released/OhridReleaseOriginals.lean"
python3 -B tools/render_onestrata_ohrid_custody.py --output /tmp/ohrid-custody.lean
cmp /tmp/ohrid-custody.lean "$packet/OhridStudyCustody.lean"
sh "$packet/approved-linux/replay-originals.sh" APPROVED_ENVIRONMENT FRESH_OUTPUT_DIRECTORY
```

Named kernel results and original object identities are retained in
`approved-linux/replay.json` and `approved-linux/custody-replay.json`.
