# Regional inverse extension on a feature pseudometric

The Core regional inverse retains a joint witness across the donor and target sites. For one quantity, `GeoLean.Numerics.RegionalLipschitzExtension.compatible_iff_symmetric_bounds` identifies its paired affine inequalities with the absolute Lipschitz bound. The applicable feature pseudometric must agree with the actual frozen descriptor and distance calculation. Core uses the scaled L1 sum of absolute feature differences. The nonnegative constant is specific to the modeled quantity.

`values_eq_of_zero_distance` forces equality of the fitted values whenever two enrolled features have zero pseudodistance. Equal feature vectors require equality even when their site IDs differ. As a result, one value can be assigned to each point in the image of the feature map. `compatible_iff_extension` applies Mathlib's real-valued Lipschitz extension to that image and proves the converse by restriction. A finite roster is an instance of the generic index type. `bounded_extension_iff` adds a universal scalar interval prior by clamping the extension. The clamp fixes all enrolled values in the prior and preserves the same Lipschitz constant.

Applying the result separately to each coordinate keeps the joint witness unchanged at every enrolled donor and target. Any cross-coordinate constraints already checked there still hold at those sites. Cross-coordinate physical constraints elsewhere, field identification, the physical regional constant, descriptor adequacy, fit custody and independent regional transfer require separate evidence.

The module is directly importable. Independent Lean elaboration, axiom review, inverse solves and forecasts remain deferred. Preparation used existing local source.
