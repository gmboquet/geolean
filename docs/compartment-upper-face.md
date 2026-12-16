# Upper-face and finite-horizon compartment bounds

Core's antecedent-state `_operator` admits ordered coefficient bands with nonnegative off-diagonal lower bounds. Its `_tube` check uses the upper matrix and forcing cap. The coefficient-envelope order applies only to nonnegative state coordinates.

`GeoLean.Numerics.CompartmentUpperFace.upperFaceRate_eq_native` identifies the first native row expression. On the selected upper face, the diagonal acts on the exact cap, including any negative diagonal. Nonnegative off-diagonal coefficients let every other state coordinate be replaced by its cap. `inward_upper_face` makes the resulting pointwise rate nonpositive when the checked expression is nonpositive.

`growthCeiling_eq_native` identifies the second expression with the diagonal clamped at zero. `affine_rate_le_growthCeiling` bounds the affine rate throughout the admissible nonnegative box. `growthCeiling_nonnegative` gives the sign needed for the finite-time estimate when the caps and upper source are nonnegative.

`prefix_increment_le_of_derivative` integrates an independently covered rate ceiling using continuity on the closed prefix and a derivative inequality in its interior. If the opening upper bound plus the horizon times that growth ceiling fits under the cap, `at_most_cap_of_increment` bounds the state by the cap on every covered prefix. With a strict opening, `strict_before_horizon_of_increment` excludes reaching the cap strictly before the horizon, even when the horizon budget allows equality. The positive-growth and zero-growth cases use different strictness premises.

The face lemma is a statement about an instantaneous rate on an admitted face. Physical applicability, existence and nonnegativity of the trajectory, a proof that the derivative is covered up to a proposed exit, and invariance for nonsmooth or inadequately specified dynamics require separate evidence. A qualified upper forcing estimate is an input to the rate ceiling. The positive affine series comparison retains its separate role.

The source imports directly. Lean elaboration, axiom review and numerical or scientific replay remain deferred. Preparation used local source only.
