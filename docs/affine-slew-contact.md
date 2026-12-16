# Affine contact projection on one forecast slab

A forecast slab supplies a conditional initial interval and signed increment slopes. For elapsed time in the registered closed slab, a trajectory covered by that opening and the stated increment bounds can attain the threshold only where the lower affine envelope is at or below it and the upper envelope is at or above it.

`GeoLean.Numerics.AffineSlewContact.mem_clipLE_iff` gives the exact closed clipping rule for one affine inequality over an ordered field. A positive slope clips the upper edge, a negative slope clips the lower edge, and a zero slope either preserves or empties the span. Using closed edges retains threshold equality and valid singleton spans. A reversed interval is empty by the closed interval definition. `mem_contactRegion_iff` combines the lower rule and the negated upper rule. `threshold_contact_mem` and `trajectory_contacts_subset` connect the exact projected set to conditional trajectory values. `clock_shift_mem_Icc_iff` transfers a closed band to an exact common clock origin.

The set contains all conditional threshold contacts and may include times with no actual contact. The proof supplies no rate-source, opening-source, physical-model or numerical-trajectory applicability evidence. Independent Lean elaboration and kernel review remain deferred. This source was prepared by reading existing local definitions and statements. No Lean, scientific executable, protected source or external resource was used.

The threshold-band form uses the upper threshold for the lower envelope
and the lower threshold for the upper envelope. An uncertain common
offset widens the two time edges. These two calculations give outer
enclosures and preserve the dependence on one fixed threshold and on
one actual clock offset throughout a trajectory.
