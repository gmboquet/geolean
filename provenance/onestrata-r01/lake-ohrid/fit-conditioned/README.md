# Lake Ohrid shared laboratory-fit forecast

The two arms use the same original masked heights, occurrence slots, 0.1 Ma nominal cells, and analytical ranges for Fall A2 and SUL2-22. Each anchor assigns its mass according to the exact intersection between its reported nominal two-sigma interval and the cell. The younger anchor gives cells 4 and 5 weights 13/18 and 5/18. The older anchor gives cell 7 all its weight. Both arms sum over weakly descending age-cell paths in ascending height order. The checkpoint arm uses the observed original occurrence probabilities and the laboratory-only arm gives all ages equal weight at those slots.

The full checkpoint receipt records one little-endian float32 tensor of 22 occurrence rows by 7,000 cells. The two masked forwards produced the same tensor, and each masked row matches the earlier retained raw forecast. The four fitted target distributions have support on cells 4–7. Both depth targets give identical fitted distributions within each arm. Under uniform density within each cell, the checkpoint arm has mean 0.627059 Ma and the laboratory-only arm 0.624757 Ma. Their masses in cell 7 are about 0.298829 and 0.291262, respectively. These fit-only predictions use the reported nominal calibrations. Absolute calibration, cross-site correlation and age variation within each cell remain separate scientific premises.

The computation used only frozen fit inputs. Its recurrence was checked against exhaustive enumeration on a small case. The actual laboratory-only arm was also independently checked by counting monotone sequences on either side of each anchored cell. Both numerical arms normalized to within `1e-67` at 70 significant decimal digits. Reopen the retained originals from the repository root with the following command and compare the result with `forecast.json`.

```sh
ohrid=provenance/onestrata-r01/lake-ohrid
python3 -B tools/fit_onestrata_ohrid_forecast.py \
  "$ohrid/checkpoint-forward/forecast-inputs.json" \
  "$ohrid/checkpoint-forward/unwindowed-checkpoint-marginals.json" \
  "$ohrid/fit-conditioned/observed-occurrence-factors" /tmp/ohrid-fit-recomputed.json
cmp "$ohrid/fit-conditioned/forecast.json" /tmp/ohrid-fit-recomputed.json
```
