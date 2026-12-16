# First sampled attainment in a rectangular branch

The proof source models the ordered labels in Core's `scicert.numerics.uncertainty_worlds.project_first_samples` with `Fin n`. One fixed threshold lies in the supplied closed threshold interval. A known cell constrains a sample to its closed band and a missing cell imposes no value constraint in the rectangular projection. The normalized direction is inclusive at or above. Core handles at or below by negating and reordering the endpoints before applying the same scan.

`threshold_le_latest_iff` gives the latest threshold compatible with an inclusive hit at the queried label. It is the minimum of the threshold upper bound and the current cell upper bound when known, or the threshold upper bound when that cell is missing. `firstPossible_iff` states that this latest threshold must be at or above the threshold lower bound and strictly greater than every known earlier cell lower bound. The witness chooses that common threshold, uses the known current upper endpoint or the threshold itself at an absent current cell, and assigns each other known cell its lower endpoint. For an absent earlier cell, subtracting one from the threshold supplies a strict miss. The separate `above_pushKnownLower_iff` shows why the scan can keep the maximum of the earlier known lower endpoints. The eligibility check occurs before adding the current cell to the running maximum.

`nonattainmentPossible_iff` uses the threshold upper endpoint as the common witness and the same low choices at every label. It requires that endpoint to strictly exceed all known lower endpoints. Equality is a hit, including for singleton bands.

These statements apply to one rectangular outer branch with a supplied threshold band. Mathematically admissible rectangular witnesses can violate physical dependencies among outputs. Physical joint feasibility, continuous crossing, and between-label recrossing require separate evidence. Missing original inputs and missing threshold bands retain Core's open status.

The GeoLean module is directly importable. Independent Lean elaboration and kernel review remain deferred. Preparation used local source only.
