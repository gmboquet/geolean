# OneStrata R01 interval mass handoff

This source advances G05 in the OneStrata work plan. It provides an additional obligation for `GL-PILOT-ONESTRATA-R01-BIND-REQUEST` when the candidate claims that a reported age interval retains its nominal marginal mass.

[IntervalReadout.lean](../lean/GeoLean/OneStrata/R01/IntervalReadout.lean) uses a finite Ma grid, closed interval bounds from younger to older, nonnegative rational weights, and a positive normalizing total where division is used. An envelope that contains every selected bin retains their total weight. Widening preserves a nominal mass lower bound. Intersecting with a fixed-age band can reduce mass. If the lower bound on retained weight is at least the upper bound on the nominal threshold, the interval meets the nominal mass. If the upper bound on retained weight is below the lower bound on the threshold, it falls below nominal.

The readout ranks all bins by descending exact weight and breaks equal weights by ascending bin index. `rankedBins_perm` and `rankedBins_sorted` state the ranking properties. Given a strictly increasing Ma grid, `tie_prefers_younger` interprets the smaller index as a younger age. `rankedSelection_spec` states that the selected prefix reaches the nominal weight threshold and every shorter prefix falls below it. The raw band encloses the selected ages and the reported mean.

In base-to-top order, `widenSection` takes the minimum younger endpoint among all bands up to the current horizon and the maximum older endpoint from that horizon onward. `widenSection_ordered` and `sectionOrdered_pairwise` compose to give nonincreasing endpoints for every earlier–later pair. `orderedBand_meets_nominal` states that this widening retains the nominal mass at a horizon under the stated exact weights. Intersecting one horizon with a fixed-age band requires a separate order and mass check.

## Posterior mean

The supplement's equation (55) gives the dot product of the ages with an exactly normalized marginal. `weightedAgeSum` gives that dot product for the supplied rational weights, and `posteriorMean` divides it by their exact positive sum. `posteriorMean_of_unit_mass` equates them when the sum is one.

`posteriorMean_from_sum_bounds` propagates nonnegative dot product bounds and positive weight sum bounds through normalization. The lower endpoint divides the lower dot product bound by the upper weight sum bound. The upper endpoint uses the upper dot product bound and the lower weight sum bound. `abs_error_from_enclosure` turns either enclosure into an absolute error bound in Ma around a reported value. The generated SciCert proof checks the dot product and weight sum against exact rationals, then applies these theorems to the outward-rounded bounds and error radii it reports.

These results apply to the stored marginal. The correspondence between stored weights and the ideal monotone-path posterior, the producer's numeric implementation and the observable date require their own evidence. Independent dates are needed to assess field calibration. The protected proxy-loss source covers a separate R01 endpoint.

## Linux replay

The approved offline Linux arm64 replay compiled the corrected interval readout and all six standalone fixture declarations. The controls check the younger-bin tie, the first prefix reaching nominal mass, clipping that loses nominal mass, section widening, normalization when the stored weights sum to one half, and a closed error enclosure for the reported mean. All 21 selected declarations passed the named axiom audit. [Standalone fixture](../tests/lean/accept/OneStrataR01IntervalReadout.lean)

The original branch module failed to compile because the sort theorem's comparison proof was underconstrained and a local identifier used a reserved word. The correction preserves the ranked algorithm and theorem statements. The earlier SciCert vendored source has SHA-256 `cc03ef3a8e66f8f0704287de8db73b18ec60ddef74f098e61ed175d06ab1676b`. SciCert carries the corrected module at source revision `0e8b9e4cc`. Installed consumer replay remains pending.

The fixture uses exact finite rational weights. The R01 request binding still needs the original pre-window probability vectors, inference grid and resolved factors or the approved measured producer replay. It also needs the signed adoption, installed witness and independent dating and proxy releases. Retain the versioned producer and consumer wires and attach the resulting candidate-specific proof after the SciCert implementation gate.

## Supplied producer readout

The producer orders bins by decreasing probability without requesting a stable tie order. Its fixed-age branch clamps each endpoint into the anchor, then includes the reported center again. The reference's younger-first tie rule and section widening are separate operations.

[`ProducerReadout.lean`](../lean/GeoLean/OneStrata/R01/ProducerReadout.lean) proves when the clamped band retains nominal mass, either from the actual selected bins or from a hard anchor that already contains all positive posterior support. It also bounds retained mass by the fixed band's mass when the reported center is inside that band. Three exact controls cover equal-weight choices that change the endpoints, an out-of-anchor center and a clamp that loses mass. The numerical producer trace must bind the actual selected bins, reported center and final bands.

The same targeted Linux replay checked [floored score fusion](../lean/GeoLean/OneStrata/R01/ScoreFusion.lean), [transition weights](../lean/GeoLean/OneStrata/R01/TransitionPath.lean), [the conditional second-pass linear prior](../lean/GeoLean/OneStrata/R01/LinearAgePrior.lean) and [window eligibility](../lean/GeoLean/OneStrata/R01/WindowEligibility.lean). [Producer controls and named axiom audit](../tests/lean/accept/OneStrataR01ProducerReadout.lean)

The macOS source integration checked the producer readout and statistical fixtures with 33 named declaration audits. The Gaussian module used the local Mathlib cache at the locked revision. Candidate-bound publication still requires the selected original producer and measurement evidence. [Integration audit](../provenance/onestrata-r01/producer-readout-audit.json)
