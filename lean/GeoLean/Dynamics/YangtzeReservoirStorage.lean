import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Yangtze Three Gorges Reservoir storage--water-level relation

Yang et al., *Decline of Yangtze River water and sediment discharge: Impact
from natural and anthropogenic changes*, Scientific Reports 5, 12581 (2015),
DOI `10.1038/srep12581`, physical page 10, Eq. (1), prints

`S_C = 4.4585 W^4.433`

for Three Gorges Reservoir design storage capacity at water levels of
135--175 m. The source identifies `S_C` with storage in m³ and `W` with water
level in m. The prefactor therefore carries the empirical units required by
the displayed numerical relation; it is not asserted to be dimensionless.

This module adopts the printed rounded coefficients as an exact definition only
for source-bounded algebra and calculus. `Real.rpow` represents the nonintegral
power, and positivity hypotheses keep its base in the intended real domain.
The 135--175 m interval is retained explicitly for source-regime claims.
Positive-domain lemmas are mathematical properties of the adopted expression,
not claims that the empirical fit is physically valid outside that interval.

The source calculates annual storage change by subtracting values at two
31 December water levels. `storageChange` records precisely that signed
construction. The inverse level--storage identities below are exact algebraic
consequences of the same adopted power law, not recovered bathymetry.

No fitted-parameter recovery, water-balance closure, counterfactual
attribution, observational validation, numerical replay, or complete-paper
proof is claimed.
-/

namespace GeoLean.Dynamics.YangtzeReservoirStorage

open Set

/-- Printed prefactor `4.4585` in Eq. (1), represented exactly as a rational
real. It carries the empirical units needed to return storage in m³. -/
noncomputable def storagePrefactor : ℝ := 44585 / 10000

/-- Printed real exponent `4.433` in Eq. (1), represented exactly. -/
noncomputable def storageExponent : ℝ := 4433 / 1000

/-- Lower endpoint of the source's stated fit regime, in m. -/
noncomputable def minimumSourceLevel : ℝ := 135

/-- Upper endpoint of the source's stated fit regime, in m. -/
noncomputable def maximumSourceLevel : ℝ := 175

/-- Closed 135--175 m water-level interval stated for Eq. (1). -/
noncomputable def sourceLevelRegime : Set ℝ :=
  Icc minimumSourceLevel maximumSourceLevel

/-- Source-faithful Eq. (1): design storage capacity as a function of water
level. The real variables carry the source units described in the module
header; the prefactor is empirical and unit-carrying. -/
noncomputable def storageCapacity (waterLevel : ℝ) : ℝ :=
  storagePrefactor * waterLevel ^ storageExponent

/-- Signed storage change between two water levels. For the source's annual
calculation, the arguments are the previous and current 31 December levels. -/
noncomputable def storageChange (initialLevel finalLevel : ℝ) : ℝ :=
  storageCapacity finalLevel - storageCapacity initialLevel

/-- Exact algebraic inverse of Eq. (1), on positive storage values. This is an
inverse of the adopted empirical expression, not an independent bathymetric
water-level measurement model. -/
noncomputable def waterLevelOfStorage (storage : ℝ) : ℝ :=
  (storage / storagePrefactor) ^ storageExponent⁻¹

/-- Derivative of the adopted storage expression with respect to water level. -/
noncomputable def storageDerivative (waterLevel : ℝ) : ℝ :=
  storageExponent * storagePrefactor * waterLevel ^ (storageExponent - 1)

/-- The printed prefactor is strictly positive. -/
theorem storagePrefactor_pos : 0 < storagePrefactor := by
  norm_num [storagePrefactor]

/-- The printed exponent is strictly positive. -/
theorem storageExponent_pos : 0 < storageExponent := by
  norm_num [storageExponent]

/-- Every water level in the stated 135--175 m regime is positive, supplying
the positive-base premise required for the real power. -/
theorem sourceLevelRegime_level_pos {waterLevel : ℝ}
    (inRegime : waterLevel ∈ sourceLevelRegime) : 0 < waterLevel := by
  exact lt_of_lt_of_le (by norm_num [minimumSourceLevel]) inRegime.1

/-- Eq. (1) assigns strictly positive storage to every positive water level. -/
theorem storageCapacity_pos {waterLevel : ℝ}
    (levelPositive : 0 < waterLevel) : 0 < storageCapacity waterLevel := by
  exact mul_pos storagePrefactor_pos
    (Real.rpow_pos_of_pos levelPositive storageExponent)

/-- Storage is positive throughout the source's stated level regime. -/
theorem storageCapacity_pos_of_mem_sourceLevelRegime {waterLevel : ℝ}
    (inRegime : waterLevel ∈ sourceLevelRegime) : 0 < storageCapacity waterLevel :=
  storageCapacity_pos (sourceLevelRegime_level_pos inRegime)

/-- The adopted storage expression is strictly increasing on positive water
levels. This is an algebraic property of Eq. (1), not a causal attribution. -/
theorem storageCapacity_strictMonoOn_positive :
    StrictMonoOn storageCapacity (Ioi 0) := by
  intro lowerLevel lowerPositive upperLevel _upperPositive levelOrder
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow lowerPositive.le levelOrder storageExponent_pos)
    storagePrefactor_pos

/-- Strict monotonicity specialized to the source's closed 135--175 m regime. -/
theorem storageCapacity_strictMonoOn_sourceLevelRegime :
    StrictMonoOn storageCapacity sourceLevelRegime := by
  exact storageCapacity_strictMonoOn_positive.mono
    (fun _ inRegime => sourceLevelRegime_level_pos inRegime)

/-- Non-strict monotonicity on positive levels, useful for storage bounds and
signed annual differences. -/
theorem storageCapacity_monotoneOn_positive :
    MonotoneOn storageCapacity (Ioi 0) :=
  storageCapacity_strictMonoOn_positive.monotoneOn

/-- On the stated fit regime, Eq. (1) is bounded by its exact values at 135 m
and 175 m. No decimal approximation of either endpoint value is introduced. -/
theorem storageCapacity_mem_endpoint_Icc {waterLevel : ℝ}
    (inRegime : waterLevel ∈ sourceLevelRegime) :
    storageCapacity waterLevel ∈
      Icc (storageCapacity minimumSourceLevel)
        (storageCapacity maximumSourceLevel) := by
  have levelNonnegative : 0 ≤ waterLevel :=
    (sourceLevelRegime_level_pos inRegime).le
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num [minimumSourceLevel]) inRegime.1
        storageExponent_pos.le) storagePrefactor_pos.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow levelNonnegative inRegime.2 storageExponent_pos.le)
      storagePrefactor_pos.le

/-- At every nonzero level, the derivative of Eq. (1) is exactly
`4.433 * 4.4585 * W^3.433`. Positive levels are the intended source domain. -/
theorem hasDerivAt_storageCapacity {waterLevel : ℝ}
    (levelNonzero : waterLevel ≠ 0) :
    HasDerivAt storageCapacity (storageDerivative waterLevel) waterLevel := by
  unfold storageCapacity storageDerivative
  convert (Real.hasDerivAt_rpow_const (x := waterLevel) (p := storageExponent)
    (Or.inl levelNonzero)).const_mul storagePrefactor using 1
  ring

/-- The derivative expression is strictly positive at every positive level. -/
theorem storageDerivative_pos {waterLevel : ℝ}
    (levelPositive : 0 < waterLevel) : 0 < storageDerivative waterLevel := by
  exact mul_pos (mul_pos storageExponent_pos storagePrefactor_pos)
    (Real.rpow_pos_of_pos levelPositive (storageExponent - 1))

/-- The derivative is strictly positive throughout the stated fit regime. -/
theorem storageDerivative_pos_of_mem_sourceLevelRegime {waterLevel : ℝ}
    (inRegime : waterLevel ∈ sourceLevelRegime) : 0 < storageDerivative waterLevel :=
  storageDerivative_pos (sourceLevelRegime_level_pos inRegime)

/-- Exact annual storage-difference algebra from Eq. (1), including both
powers and the common prefactor. -/
theorem storageChange_eq (initialLevel finalLevel : ℝ) :
    storageChange initialLevel finalLevel =
      storagePrefactor *
        (finalLevel ^ storageExponent - initialLevel ^ storageExponent) := by
  unfold storageChange storageCapacity
  ring

/-- For positive endpoint levels, signed storage change is positive exactly
when the final water level is higher. -/
theorem storageChange_pos_iff {initialLevel finalLevel : ℝ}
    (initialPositive : 0 < initialLevel) (finalPositive : 0 < finalLevel) :
    0 < storageChange initialLevel finalLevel ↔ initialLevel < finalLevel := by
  rw [storageChange, sub_pos]
  exact storageCapacity_strictMonoOn_positive.lt_iff_lt initialPositive finalPositive

/-- For positive endpoint levels, signed storage change vanishes exactly when
the two water levels coincide. -/
theorem storageChange_eq_zero_iff {initialLevel finalLevel : ℝ}
    (initialPositive : 0 < initialLevel) (finalPositive : 0 < finalLevel) :
    storageChange initialLevel finalLevel = 0 ↔ initialLevel = finalLevel := by
  rw [storageChange, sub_eq_zero]
  constructor
  · intro equalStorage
    exact storageCapacity_strictMonoOn_positive.injOn
      initialPositive finalPositive equalStorage.symm
  · intro equalLevels
    rw [equalLevels]

/-- The algebraic inverse returns a positive level for positive storage. -/
theorem waterLevelOfStorage_pos {storage : ℝ}
    (storagePositive : 0 < storage) : 0 < waterLevelOfStorage storage := by
  exact Real.rpow_pos_of_pos
    (div_pos storagePositive storagePrefactor_pos) storageExponent⁻¹

/-- Exact storage--level round trip for positive storage. -/
theorem storageCapacity_waterLevelOfStorage {storage : ℝ}
    (storagePositive : 0 < storage) :
    storageCapacity (waterLevelOfStorage storage) = storage := by
  unfold storageCapacity waterLevelOfStorage
  rw [Real.rpow_inv_rpow
    (div_pos storagePositive storagePrefactor_pos).le storageExponent_pos.ne']
  field_simp [storagePrefactor_pos.ne']

/-- Exact level--storage round trip for positive water level. -/
theorem waterLevelOfStorage_storageCapacity {waterLevel : ℝ}
    (levelPositive : 0 < waterLevel) :
    waterLevelOfStorage (storageCapacity waterLevel) = waterLevel := by
  unfold waterLevelOfStorage storageCapacity
  have normalizedPower :
      storagePrefactor * waterLevel ^ storageExponent / storagePrefactor =
        waterLevel ^ storageExponent := by
    field_simp [storagePrefactor_pos.ne']
  rw [normalizedPower,
    Real.rpow_rpow_inv levelPositive.le storageExponent_pos.ne']

#print axioms storagePrefactor_pos
#print axioms storageExponent_pos
#print axioms sourceLevelRegime_level_pos
#print axioms storageCapacity_pos
#print axioms storageCapacity_pos_of_mem_sourceLevelRegime
#print axioms storageCapacity_strictMonoOn_positive
#print axioms storageCapacity_strictMonoOn_sourceLevelRegime
#print axioms storageCapacity_monotoneOn_positive
#print axioms storageCapacity_mem_endpoint_Icc
#print axioms hasDerivAt_storageCapacity
#print axioms storageDerivative_pos
#print axioms storageDerivative_pos_of_mem_sourceLevelRegime
#print axioms storageChange_eq
#print axioms storageChange_pos_iff
#print axioms storageChange_eq_zero_iff
#print axioms waterLevelOfStorage_pos
#print axioms storageCapacity_waterLevelOfStorage
#print axioms waterLevelOfStorage_storageCapacity

end GeoLean.Dynamics.YangtzeReservoirStorage
