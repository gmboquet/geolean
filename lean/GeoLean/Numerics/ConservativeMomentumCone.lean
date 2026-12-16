import Mathlib.Tactic

/-!
# Componentwise momentum bounds for conservative transfers

A finite-volume update can assemble its closing inventory from retained and
incoming material. Nonnegative weights preserve a bound on every carried
momentum component. Other impulses must be charged to their donor or retained
inventory before applying the positive drag divisor. The resulting cone includes
zero inventory without introducing a velocity quotient. The face law, continuum
stability, and source bounds are separate premises.
-/

namespace GeoLean.Numerics.ConservativeMomentumCone

open scoped BigOperators

/-- If each already charged momentum contribution fits its own inventory
weight times a common speed cap, the total also fits the cap. -/
theorem abs_charged_momentum_sum_le {ι : Type*} (donors : Finset ι)
    (weight momentum : ι → ℝ) (speedCap : ℝ)
    (constituentBound : ∀ i ∈ donors, |momentum i| ≤ weight i * speedCap) :
    |∑ i ∈ donors, momentum i| ≤ (∑ i ∈ donors, weight i) * speedCap := by
  calc
    _ ≤ ∑ i ∈ donors, |momentum i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ donors, weight i * speedCap := Finset.sum_le_sum constituentBound
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Exact inventory remaining after a bounded debit is at least the
undepleted fraction of the opening inventory. -/
theorem retained_inventory_ge_fraction {opening debit debitFraction : ℝ}
    (debitCap : debit ≤ debitFraction * opening) :
    (1 - debitFraction) * opening ≤ opening - debit := by
  calc
    _ = opening - debitFraction * opening := by ring
    _ ≤ _ := sub_le_sub_left debitCap _

/-- Bound one reconstructed hydrostatic pressure contribution by the mass
transported at the same face. The gravity wave speed is bounded by both
the donor speed and the adopted wave cap. The squared test remains meaningful
at zero depth. A common positive length or time factor can multiply both sides. -/
theorem half_hydrostatic_pressure_le_carried_charge
    (gravity depth gravityWave signedDonorSpeed waveCap : ℝ)
    (depthNonnegative : 0 ≤ depth) (waveNonnegative : 0 ≤ gravityWave)
    (waveBound : gravity * depth ≤ gravityWave ^ 2)
    (donorBound : gravityWave ≤ signedDonorSpeed) (waveCapBound : gravityWave ≤ waveCap) :
    gravity * depth ^ 2 / 4 ≤ (waveCap / 2) * (depth * signedDonorSpeed / 2) := by
  have hspeed : gravityWave ^ 2 ≤ waveCap * signedDonorSpeed := by
    calc
      _ ≤ waveCap * gravityWave := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right waveCapBound waveNonnegative
      _ ≤ _ := mul_le_mul_of_nonneg_left donorBound (waveNonnegative.trans waveCapBound)
  have hpressure := mul_le_mul_of_nonneg_right (waveBound.trans hspeed) depthNonnegative
  calc
    gravity * depth ^ 2 / 4 = (gravity * depth * depth) / 4 := by ring
    _ ≤ (waveCap * signedDonorSpeed * depth) / 4 := div_le_div_of_nonneg_right hpressure (by norm_num)
    _ = _ := by ring

/-- When a positive fraction of opening inventory remains, charge an
opening-inventory-proportional pressure or wall contribution to actual
retained inventory. This bound needs no division by the state. -/
theorem retained_momentum_le_charge
    (opening retained fraction transported force duration speedCap forceCap : ℝ)
    (fractionPositive : 0 < fraction) (durationNonnegative : 0 ≤ duration)
    (forceCapNonnegative : 0 ≤ forceCap)
    (retention : fraction * opening ≤ retained)
    (transportBound : |transported| ≤ retained * speedCap)
    (forceBound : |force| ≤ opening * forceCap) :
    |transported + duration * force| ≤ retained * (speedCap + duration * forceCap / fraction) := by
  have hopening : opening ≤ retained / fraction :=
    (le_div_iff₀ fractionPositive).2 (by simpa only [mul_comm] using retention)
  have hforce := forceBound.trans (mul_le_mul_of_nonneg_right hopening forceCapNonnegative)
  calc
    _ ≤ |transported| + |duration * force| := abs_add_le _ _
    _ = |transported| + duration * |force| := by rw [abs_mul, abs_of_nonneg durationNonnegative]
    _ ≤ retained * speedCap + duration * ((retained / fraction) * forceCap) :=
      add_le_add transportBound (mul_le_mul_of_nonneg_left hforce durationNonnegative)
    _ = _ := by ring

/-- A conservative momentum cone implies exact zero momentum when the
remaining inventory vanishes. -/
theorem momentum_eq_zero_of_dry {inventory momentum speedCap : ℝ}
    (cone : |momentum| ≤ inventory * speedCap) (dry : inventory = 0) :
    momentum = 0 := by
  have h : |momentum| ≤ 0 := by simpa only [dry, zero_mul] using cone
  obtain ⟨lower, upper⟩ := abs_le.mp h
  linarith only [lower, upper]

/-- Combine nonnegative retained and incoming inventory after each
momentum term, including any pressure or source charge, has been bounded on
its own weight. Positive drag rescales the velocity bound, and zero closing
inventory forces zero momentum. This applies separately to each component. -/
theorem closing_charged_momentum_cone {ι : Type*} (donors : Finset ι)
    (weight momentum : ι → ℝ) (retained retainedMomentum drag speedCap : ℝ)
    (weightNonnegative : ∀ i ∈ donors, 0 ≤ weight i)
    (constituentBound : ∀ i ∈ donors, |momentum i| ≤ weight i * speedCap)
    (retainedNonnegative : 0 ≤ retained)
    (retainedBound : |retainedMomentum| ≤ retained * speedCap)
    (dragPositive : 0 < drag) :
    let depth := retained + ∑ i ∈ donors, weight i
    let closingMomentum := (retainedMomentum + ∑ i ∈ donors, momentum i) / drag
    0 ≤ depth ∧ |closingMomentum| ≤ depth * (speedCap / drag) ∧
      (depth = 0 → closingMomentum = 0) := by
  dsimp only
  have hincoming := abs_charged_momentum_sum_le donors weight momentum speedCap constituentBound
  have hmomentum : |retainedMomentum + ∑ i ∈ donors, momentum i| ≤
      (retained + ∑ i ∈ donors, weight i) * speedCap := by
    calc
      _ ≤ |retainedMomentum| + |∑ i ∈ donors, momentum i| := abs_add_le _ _
      _ ≤ retained * speedCap + (∑ i ∈ donors, weight i) * speedCap :=
        add_le_add retainedBound hincoming
      _ = _ := by ring
  have hdischarge :
      |(retainedMomentum + ∑ i ∈ donors, momentum i) / drag| ≤
        (retained + ∑ i ∈ donors, weight i) * (speedCap / drag) := by
    rw [abs_div, abs_of_pos dragPositive, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmomentum dragPositive.le
  exact ⟨add_nonneg retainedNonnegative (Finset.sum_nonneg weightNonnegative),
    hdischarge, momentum_eq_zero_of_dry hdischarge⟩

#print axioms abs_charged_momentum_sum_le
#print axioms retained_inventory_ge_fraction
#print axioms half_hydrostatic_pressure_le_carried_charge
#print axioms retained_momentum_le_charge
#print axioms momentum_eq_zero_of_dry
#print axioms closing_charged_momentum_cone

end GeoLean.Numerics.ConservativeMomentumCone
