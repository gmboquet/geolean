# Weighted bounded contrasts with exact dyadic arithmetic

Use the direct import `GeoLean.Statistics.BoundedPairedDyadic`. It
uses Mathlib's bounded-variable sub-Gaussian moment lemma and the
independent-sum theorem, as well as GeoLean's existing two-sided
sub-Gaussian tail, numerical coverage transport and finite risk union.
Each contrast's actual paired effects must have the declared
almost-sure ranges and be independent under the selected probability
law. The weights are fixed within that contrast. Different unit
ranges and expectations are allowed. No cross-contrast independence
is needed for the family union.

The Core runtime's `squared_weighted_range` is the sum of
`(weight * (upper - lower))²`. The sub-Gaussian parameter is one
quarter of that sum. A radius whose square is at least
`k * squared_weighted_range / 2` gives a one-sided tail bound
`1 / 2^k` and the corresponding doubled two-sided bound.
The argument uses `2 ≤ exp(1)`. A zero weighted range gives
an almost-sure constant centered sum, so both strict deviation
events are null, including for radius zero.

`tail_le_risk_of_shift` checks the risk certificate via the integer
inequality `denominator ≤ numerator * 2^k`. The Python bit-length
routine proposes an exponent. Its minimality is unnecessary for
coverage and remains outside this proof. `rootIndex_sound` checks the
rounded integer square root of the scaled numerator divided by its
denominator. `outwardRadius_squared` proves the outward grid inequality
for the same division, integer square root and conditional increment
as the numerical routine. For a concrete request the caller must still
check the exact provenance of the range sum and the decimal bounds,
and that the radius numerator and denominator represent the specified
squared radius before rounding.

`weighted_dyadic_tails` uses the registered two-sided allocation
through `alpha/2` and the separate lower-deviation budget `beta`.
`weightedTarget_mem_range` justifies population clipping.
`clipped_confidence` transports a pointwise measurement enclosure,
including a full-range fallback for missing measurements. The
operational abstention on missing data remains a decision-policy rule.
For observations whose widths satisfy the registered gate, normalized
nonnegative weights keep the aggregate width within that gate.
`prospective_failure` gives the conditional alternative under the
strict gap exceeding the confidence radius, the lower deviation
radius and the observation width. The registered minimum unit
count and attainable alternative gate remain separate.

`simultaneous` takes the actual per-contrast allocations and the
registered upper bound on their sum. It preserves the same measure
and family roster. It gives no automatic spending for new or adaptive
contrasts. The procedures for proving independence, authenticating the
observations, selecting admissible repeated units and matching the
Core wire are still application obligations.

Deferred review covers non-identical unit widths, zero-width tails,
adjacent dyadic risk fractions, the exact-grid and one-increment root
cases, equal-gap failure of the strict power gate, and an overallocated family and a cross-contrast-dependent family. Lean elaboration, axiom review and
native verification remain deferred.
