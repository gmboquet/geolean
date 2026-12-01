# Flechtingen Oil R02 original geometry

This evidence advances `GL-PILOT-OIL-R02-BIND-REQUEST`. It uses the publisher's
original unloaded aperture grid and matrix-corrected mechanical loading trace
for specimen `SBT6-BE-04-10`. The selected midpoint row contains points at
0.04696 and 1.120051 mm. The largest recorded closure in the separate
33,953-row loading trace is 0.295982903 mm. The two files retain the grid and
loading observations with the publisher's attribution and license. The
geometry uses the published 0.5 mm shear offset. [GFZ originals and methods](https://doi.org/10.5880/GFZ.4.8.2021.007)

The Linux kernel decoded the three selected original decimal tokens. It
proved that the two unloaded points cannot share one aperture within the
nominal 0.006 mm allowance at each point. Under the publisher's fixed
vertical interpenetration rule, the same result holds for every closure from
zero through the observed maximum. The nominal allowance adds the two
3 μm single-face vertical accuracy figures. The calculation retains
interpolation, registration and transfer to the selected pressure-port
support as premises. Mechanical closure and the absolute geometric grid
remain separate original quantities. [Methods, sections 3.2 and 4.1](https://datapub.gfz-potsdam.de/download/10.5880.GFZ.4.8.2021.007cEWh/2021-007_Kluge-Friederich_Data-Description.pdf)

To reproduce the selection, extract `publisher-originals.tar.gz` to a scratch
directory. Run `tools/stage_oil_r02_preload_aperture.py` with the grid, loading
trace and a fresh output directory. Compare the four emitted files to the
retained selection. A truncated grid is refused before the output directory
is created. From the GeoLean checkout, run `sh` with
`replay-approved-linux.sh`, the approved environment directory and a fresh
output directory inside an isolated Linux network namespace. The command
compiles the decimal decoder and this proof. The retained log and object
archive contain the observed kernel results.

The full candidate still needs stage-specific geometry and returns on the
matched short pressure-port segment, an independent flow comparison, and
the measured paired run. A whole-specimen heterogeneous aperture grid and
one uniformly shifted approximation establish only the conditional result
above.
