# A shared strict margin for sampled threshold labels

Import `GeoLean.Numerics.SharedSampleThresholdMargin`. The finite-prefix
argument reuses `GeoLean.Validation.StrictBalanceFeasibility`. Each
earlier reading gives one strict row with the same threshold as its
bound. The existing finite proof supplies one positive slack, including
the empty prefix. That witness also works for the uncapped existence
statement used here. The numerical objective can still optimize the
full margin on a nonempty prefix.

`firstAt_iff` uses a finite ordered rank and treats equality as high at
the queried rank. `firstAt_zero_iff_high` gives the inclusive-only
query used for an empty strict prefix. `nonattainment_iff` requires
every scheduled reading to be strictly low and never adds a high row.
`outcome_iff_positive_margin` matches the closed inequalities used
by the shared-threshold optimization.

`physical_outcome_excluded_of_nonpositive_margin` applies to a
particular sampled outcome after embedding each admitted physical
trajectory into one admitted relaxed witness. The embedding preserves
every reading on its rank and the shared threshold. A checked upper
margin of zero then excludes that outcome. Infeasibility implies the
same conditional exclusion through a vacuous upper implication. A
positive optimum only demonstrates feasibility within this relaxation.
The first rank needs feasibility alone, including its allowed equality.

The application must justify the ordered readout supports, exact
threshold identity and the outer LP cover. It must check the actual
dual or Farkas certificate against the augmented rational rows.
Continuous-time crossings, field applicability and the runtime-to-Lean
wire correspondence stay open. Deferred review covers equal-to-
threshold prefixes, an empty prefix, a nonattainment roster and an
invalid cover whose threshold or readout differs. Direct-import source
only. No Lean elaboration, axiom review or native check ran.
