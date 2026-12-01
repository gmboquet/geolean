# U1334A original focal count comparison

The original sample is `320-U1334A-10H-5,30-31` at 90.505 m CSF-A. In
6.478 g of sampled sediment, the census reports nine *Dentoglobigerina
venezuelana* and one *Paragloborotalia siakensis*. The registered comparison
conditions on these ten focal individuals. It partitions each original age
marginal at 22.952 Ma and mixes the same two age-band binomial laws, with
success probabilities 15/19 and 25/49. The comparison gives a larger exact
observed-count probability to the checkpoint marginal. The Lean theorem
encloses its negative log score minus the magnetic fit-only score in
`[-0.019, -0.018]`.

The data source is Liebrand, Diederik et al. (2024), *Planktonic foraminifera
counts and their oxygen and carbon isotopes at the IODP site 320-U1334*
[dataset], PANGAEA, CC BY 4.0. [Original dataset](https://doi.pangaea.de/10.1594/PANGAEA.967480)

The host renderer hashes and decodes the retained source files. It selects
the exact census row, reproduces the age split from the two fit anchors,
checks that the held sample is absent from the fit roster and reconstructs
both weight pairs from the original marginal point masses. Lean checks the
resulting exact-rational arithmetic, positive probabilities, ratio and
real score interval. Hashing, source selection and decoding are host checks.
The within-age-band binomial law and central-age assignment are scientific
premises. One released count leaves age-model validity, sampling and
preservation, checkpoint exposure, independent dating and field qualification
open. This proof is a bounded continuation of
`GL-PILOT-ONESTRATA-R01-BIND-REQUEST`.

## Replay

Extract the included inputs in a new directory and regenerate the Lean
source. Compare the generated file with the retained source.

```bash
root=release/formal-handoffs/GL-PILOT-ONESTRATA-R01/u1334a-focal
stage=$(mktemp -d)
tar -xzf "$root/originals.tar.gz" -C "$stage"
python3 tools/replay_onestrata_u1334a_focal.py "$stage/originals" "$stage/U1334AFocalOriginal.lean"
cmp "$stage/U1334AFocalOriginal.lean" "$root/U1334AFocalOriginal.lean"
mkdir -p "$stage/lean/GeoLean/OneStrata/R01"
cp lean/GeoLean/OneStrata/R01/FocalCountLikelihood.lean "$stage/lean/GeoLean/OneStrata/R01/"
cp "$root/replay-approved-linux.sh" "$stage/"
```

Stage those files on the approved Linux guest and invoke the runner inside
a loopback-only network namespace. The runner uses the restored approved
Lean bundle and reports direct import identities, compilation times and
named axiom audits.

```bash
sudo -n unshare --net runuser -u "$(id -un)" -- bash "$stage/replay-approved-linux.sh" "$stage"
```
