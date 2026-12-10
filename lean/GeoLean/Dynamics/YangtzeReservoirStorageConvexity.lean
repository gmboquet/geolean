import GeoLean.Dynamics.YangtzeReservoirStorage
import Mathlib.Analysis.Convex.Deriv

/-!
# Convexity of the Yangtze reservoir storage--level fit

This module extends only the mathematical analysis of Eq. (1) formalized in
`GeoLean.Dynamics.YangtzeReservoirStorage`: Yang et al., Scientific Reports 5,
12581 (2015), DOI `10.1038/srep12581`, physical page 10, prints

`S_C = 4.4585 W^4.433`

for Three Gorges Reservoir design storage capacity at water levels of
135--175 m. The rounded printed coefficients remain exact rational constants
only for this source-bounded formal analysis. `S_C` is in m³, `W` is in m, and
the empirical prefactor carries the units required by the displayed relation.
Consequently the first derivative has the corresponding storage-per-level
units and the second derivative has storage-per-level-squared units; neither
coefficient is declared dimensionless.

For positive `W`, the second derivative is exactly

`4.433 * 3.433 * 4.4585 * W^2.433`.

We prove its positivity and strict increase, strict monotonicity of the first
derivative, and strict convexity of storage on the positive domain and on the
closed 135--175 m source regime. Positive-domain statements are properties of
the adopted expression, not claims of empirical validity outside the fit
regime. The convexity proofs use the derivative characterization together with
the kernel-checked power-law derivative identities.

No bathymetric reconstruction, observations, unrounded fitted parameters,
water balance, counterfactual or causal attribution, validation, numerical
replay, or complete-paper claim is made.
-/

namespace GeoLean.Dynamics.YangtzeReservoirStorageConvexity

open Set
open GeoLean.Dynamics.YangtzeReservoirStorage

/-- Exact second derivative of the adopted Eq. (1) storage expression. -/
noncomputable def storageSecondDerivative (waterLevel : ℝ) : ℝ :=
  storageExponent * (storageExponent - 1) * storagePrefactor *
    waterLevel ^ (storageExponent - 2)

/-- The printed exponent `4.433` is greater than one, so the first derivative
has a positive power and positive second-derivative coefficient. -/
theorem one_lt_storageExponent : 1 < storageExponent := by
  norm_num [storageExponent]

/-- The printed exponent `4.433` is greater than two, so the second derivative
is itself strictly increasing on the positive domain. -/
theorem two_lt_storageExponent : 2 < storageExponent := by
  norm_num [storageExponent]

/-- At every nonzero level, differentiating the first-derivative expression
gives exactly `4.433 * 3.433 * 4.4585 * W^2.433`. -/
theorem hasDerivAt_storageDerivative {waterLevel : ℝ}
    (levelNonzero : waterLevel ≠ 0) :
    HasDerivAt storageDerivative (storageSecondDerivative waterLevel) waterLevel := by
  unfold storageDerivative storageSecondDerivative
  convert (Real.hasDerivAt_rpow_const (x := waterLevel)
    (p := storageExponent - 1) (Or.inl levelNonzero)).const_mul
      (storageExponent * storagePrefactor) using 1
  ring_nf

/-- The second derivative is the derivative of the first-derivative expression
at every nonzero level. -/
theorem deriv_storageDerivative {waterLevel : ℝ}
    (levelNonzero : waterLevel ≠ 0) :
    deriv storageDerivative waterLevel = storageSecondDerivative waterLevel :=
  (hasDerivAt_storageDerivative levelNonzero).deriv

/-- The first derivative is strictly positive and has a strictly positive
second derivative throughout the positive domain. -/
theorem storageSecondDerivative_pos {waterLevel : ℝ}
    (levelPositive : 0 < waterLevel) : 0 < storageSecondDerivative waterLevel := by
  have exponentMinusOnePositive : 0 < storageExponent - 1 :=
    sub_pos.mpr one_lt_storageExponent
  exact mul_pos
    (mul_pos (mul_pos storageExponent_pos exponentMinusOnePositive)
      storagePrefactor_pos)
    (Real.rpow_pos_of_pos levelPositive (storageExponent - 2))

/-- The second derivative is strictly positive on the stated 135--175 m
source regime. -/
theorem storageSecondDerivative_pos_of_mem_sourceLevelRegime {waterLevel : ℝ}
    (inRegime : waterLevel ∈ sourceLevelRegime) :
    0 < storageSecondDerivative waterLevel :=
  storageSecondDerivative_pos (sourceLevelRegime_level_pos inRegime)

/-- The first derivative of Eq. (1) is strictly increasing on positive water
levels. -/
theorem storageDerivative_strictMonoOn_positive :
    StrictMonoOn storageDerivative (Ioi 0) := by
  intro lowerLevel lowerPositive upperLevel _upperPositive levelOrder
  have exponentMinusOnePositive : 0 < storageExponent - 1 :=
    sub_pos.mpr one_lt_storageExponent
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow lowerPositive.le levelOrder exponentMinusOnePositive)
    (mul_pos storageExponent_pos storagePrefactor_pos)

/-- The first derivative is strictly increasing on the closed source regime. -/
theorem storageDerivative_strictMonoOn_sourceLevelRegime :
    StrictMonoOn storageDerivative sourceLevelRegime := by
  exact storageDerivative_strictMonoOn_positive.mono
    (fun _ inRegime => sourceLevelRegime_level_pos inRegime)

/-- Non-strict first-derivative monotonicity on the positive domain. -/
theorem storageDerivative_monotoneOn_positive :
    MonotoneOn storageDerivative (Ioi 0) :=
  storageDerivative_strictMonoOn_positive.monotoneOn

/-- The second derivative is itself strictly increasing on positive levels,
because the remaining power is `4.433 - 2 = 2.433 > 0`. -/
theorem storageSecondDerivative_strictMonoOn_positive :
    StrictMonoOn storageSecondDerivative (Ioi 0) := by
  intro lowerLevel lowerPositive upperLevel _upperPositive levelOrder
  have exponentMinusOnePositive : 0 < storageExponent - 1 :=
    sub_pos.mpr one_lt_storageExponent
  have exponentMinusTwoPositive : 0 < storageExponent - 2 :=
    sub_pos.mpr two_lt_storageExponent
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow lowerPositive.le levelOrder exponentMinusTwoPositive)
    (mul_pos (mul_pos storageExponent_pos exponentMinusOnePositive)
      storagePrefactor_pos)

/-- Strict increase of the second derivative on the stated source regime. -/
theorem storageSecondDerivative_strictMonoOn_sourceLevelRegime :
    StrictMonoOn storageSecondDerivative sourceLevelRegime := by
  exact storageSecondDerivative_strictMonoOn_positive.mono
    (fun _ inRegime => sourceLevelRegime_level_pos inRegime)

/-- The derivative of storage agrees with the explicit first-derivative
expression at every nonzero level. -/
theorem deriv_storageCapacity {waterLevel : ℝ}
    (levelNonzero : waterLevel ≠ 0) :
    deriv storageCapacity waterLevel = storageDerivative waterLevel :=
  (hasDerivAt_storageCapacity levelNonzero).deriv

/-- Storage is continuous on the positive domain, as witnessed by the existing
Eq. (1) derivative theorem. -/
theorem continuousOn_storageCapacity_positive :
    ContinuousOn storageCapacity (Ioi 0) := by
  intro waterLevel levelPositive
  exact (hasDerivAt_storageCapacity levelPositive.ne').continuousAt.continuousWithinAt

/-- The actual `deriv` of storage, not merely its explicit representative, is
strictly increasing on positive levels. -/
theorem deriv_storageCapacity_strictMonoOn_positive :
    StrictMonoOn (deriv storageCapacity) (Ioi 0) := by
  intro lowerLevel lowerPositive upperLevel upperPositive levelOrder
  rw [deriv_storageCapacity lowerPositive.ne',
    deriv_storageCapacity upperPositive.ne']
  exact storageDerivative_strictMonoOn_positive
    lowerPositive upperPositive levelOrder

/-- Eq. (1) is strictly convex on positive water levels, using strict
monotonicity of its actual derivative. -/
theorem strictConvexOn_storageCapacity_positive :
    StrictConvexOn ℝ (Ioi 0) storageCapacity := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    continuousOn_storageCapacity_positive ?_
  simpa only [interior_Ioi] using deriv_storageCapacity_strictMonoOn_positive

/-- Eq. (1) is convex on positive water levels. -/
theorem convexOn_storageCapacity_positive :
    ConvexOn ℝ (Ioi 0) storageCapacity :=
  strictConvexOn_storageCapacity_positive.convexOn

/-- Strict convexity restricted to the source's closed 135--175 m regime. -/
theorem strictConvexOn_storageCapacity_sourceLevelRegime :
    StrictConvexOn ℝ sourceLevelRegime storageCapacity := by
  exact strictConvexOn_storageCapacity_positive.subset
    (fun _ inRegime => sourceLevelRegime_level_pos inRegime)
    (by unfold sourceLevelRegime; exact convex_Icc _ _)

/-- Convexity restricted to the source's closed 135--175 m regime. -/
theorem convexOn_storageCapacity_sourceLevelRegime :
    ConvexOn ℝ sourceLevelRegime storageCapacity :=
  strictConvexOn_storageCapacity_sourceLevelRegime.convexOn

#print axioms one_lt_storageExponent
#print axioms two_lt_storageExponent
#print axioms hasDerivAt_storageDerivative
#print axioms deriv_storageDerivative
#print axioms storageSecondDerivative_pos
#print axioms storageSecondDerivative_pos_of_mem_sourceLevelRegime
#print axioms storageDerivative_strictMonoOn_positive
#print axioms storageDerivative_strictMonoOn_sourceLevelRegime
#print axioms storageDerivative_monotoneOn_positive
#print axioms storageSecondDerivative_strictMonoOn_positive
#print axioms storageSecondDerivative_strictMonoOn_sourceLevelRegime
#print axioms deriv_storageCapacity
#print axioms continuousOn_storageCapacity_positive
#print axioms deriv_storageCapacity_strictMonoOn_positive
#print axioms strictConvexOn_storageCapacity_positive
#print axioms convexOn_storageCapacity_positive
#print axioms strictConvexOn_storageCapacity_sourceLevelRegime
#print axioms convexOn_storageCapacity_sourceLevelRegime

end GeoLean.Dynamics.YangtzeReservoirStorageConvexity
