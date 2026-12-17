# Continuous-law error for a sample-held compartment ledger

Import `GeoLean.Numerics.CompartmentContinuousError`. The source uses
the same slab indexing and error terms as Core's
`numerics/compartment_continuous_error.py`.

The augmented propagator routes any missing live column mass to a
passive sink. The existing conservative uniformization contraction
then bounds the live signed inventory difference. The exact affine
propagator uses the same within-slab input on both starting states.
The local step compares its endpoint from the held opening with the
held update. Given these conditions, the accumulated error bound
adds the local defects with no per-step amplification. The initial
error term accounts for different opening states.

For a slab of length `h`, `local_defect_of_integral_majorant`
reduces the supplied Duhamel norm majorant to
`h² L² M / 2 + h L (B_uniform / 2 + B_amount_only)`.
The homogeneous distance integrates to `h²/2`. A constant uniform
rate contributes the exact backward moment `h B_uniform / 2`.
An integrable nonnegative amount-only source contributes at most
`h B_amount_only`, with no uniformity premise. Deriving the operator
and norm majorant from an admitted physical solution remains
separate. The proof assumes the bounded amount over the same slab.

`error_le_max_step_of_local` gives the endpoint bound
`H (Lmax² Mmax T / 2 + Lmax (uniformTotal / 2 + amountTotal))`
from a matched opening, nonnegative operands, maximum step `H`,
and fixed total duration and amounts. A sequence of applicable
partitions with uniform norm/mass ceilings and decreasing maximum
step has the stated first-order endpoint estimate. The bound
does not certify that any particular physical or forecast model
supplies the held parameters, exact propagator, or input totals.

The outlet error uses one shared constant rate on the same donor.
At the opening instant only the opening stock difference enters.
For positive elapsed time, `partial_movement` derives the stock
comparison from the path integral, a common speed ceiling and a
separate amount-only contribution. The resulting movement gives
the point bound. The Core slope is `L * massUpper + B_uniform/h`
and the constant amount-only allowance applies after the opening.
Integrating that affine envelope on an interval spanning part of
one slab uses the exact midpoint of the corresponding elapsed-time
offsets. The total window mean combines these errors using the exact
piece durations divided by its common length. The application must
supply a disjoint full-support partition and matching native readout.
An unknown amount concentrated into a short slab need not make the
point outlet allowance small. The endpoint rate does not imply a
uniform rate for such point observations.

Deferred review covers a lossy exterior column, distinct forcing timing
classes, zero initial error, unequal step sizes, the exact opening
point, and a mean spanning multiple slabs. Kernel elaboration, axiom
review, source-to-runtime replay, physical assumptions and field
validation remain deferred.
