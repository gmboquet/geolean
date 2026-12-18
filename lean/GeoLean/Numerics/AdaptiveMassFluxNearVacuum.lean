import GeoLean.Numerics.RealizedRusanovStencil

/-!
# Adaptive mass flux at a flat near-vacuum interface

A bound on opening water and energy does not bound the adaptive numerical
face rate. The constructed depths are positive. An independent time-step
restriction could still bound each transported impulse.
-/

namespace GeoLean.Numerics.AdaptiveMassFluxNearVacuum

open GeoLean.Dynamics.DepthIntegratedMomentumSplit (kineticEnergy)
open GeoLean.Dynamics.VacuumMomentumFluxSecant (velocity)
open GeoLean.Numerics.RealizedRusanovStencil (faceFlux)

noncomputable def pairEnergy (gravity epsilon : ℝ) : ℝ :=
  kineticEnergy (epsilon ^ 2) epsilon 0 + kineticEnergy 1 0 0 +
    gravity * ((epsilon ^ 2) ^ 2 + 1) / 2

theorem bounded_opening_inventory_and_energy {gravity epsilon : ℝ}
    (nonnegativeGravity : 0 ≤ gravity) (positive : 0 < epsilon) (small : epsilon ≤ 1 / 2) :
    epsilon ^ 2 + 1 ≤ 2 ∧ pairEnergy gravity epsilon ≤ 1 / 2 + gravity := by
  have square : epsilon ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ (1 : ℝ) / 2 + epsilon by positivity)]
  have squareSquare : (epsilon ^ 2) ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr square) (show 0 ≤ 1 + epsilon ^ 2 by positivity)]
  have depthNe : epsilon ^ 2 ≠ 0 := pow_ne_zero 2 positive.ne'
  have kinetic : epsilon ^ 2 / (2 * epsilon ^ 2) = (1 : ℝ) / 2 := by
    field_simp [depthNe] <;> ring
  constructor
  · linarith only [square]
  · unfold pairEnergy
    simp [kineticEnergy, depthNe, kinetic]
    have pressure := mul_le_mul_of_nonneg_left squareSquare nonnegativeGravity
    nlinarith only [pressure]

theorem shallow_velocity {epsilon : ℝ} (positive : 0 < epsilon) :
    velocity (epsilon ^ 2) epsilon = 1 / epsilon := by
  unfold velocity
  rw [if_neg (pow_ne_zero 2 positive.ne')]
  field_simp [positive.ne'] <;> ring

theorem adaptive_flux_le_negative_inverse {epsilon speed : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1 / 2)
    (admissibleSpeed : 1 / epsilon ≤ speed) :
    faceFlux speed (epsilon ^ 2) 1 epsilon 0 ≤ (-1 / 4) / epsilon := by
  have square : epsilon ^ 2 ≤ 1 / 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ (1 : ℝ) / 2 + epsilon by positivity)]
  have signedJump : epsilon ^ 2 - 1 ≤ 0 := by linarith only [square]
  have dissipative := mul_le_mul_of_nonpos_right admissibleSpeed signedJump
  calc
    _ ≤ faceFlux (1 / epsilon) (epsilon ^ 2) 1 epsilon 0 := by
      unfold faceFlux
      linarith only [dissipative]
    _ = (epsilon ^ 2 - 1 / 2) / epsilon := by
      unfold faceFlux
      field_simp [positive.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [square]) positive.le

/-- Every proposed rate cap fails, for every admissible speed of a suitable
positive-depth opening pair under fixed bounds on water and energy. -/
theorem energy_and_inventory_do_not_bound_face_rate {gravity cap : ℝ}
    (nonnegativeGravity : 0 ≤ gravity) (nonnegativeCap : 0 ≤ cap) :
    ∃ epsilon, 0 < epsilon ∧ epsilon ≤ 1 / 2 ∧
      epsilon ^ 2 + 1 ≤ 2 ∧ pairEnergy gravity epsilon ≤ 1 / 2 + gravity ∧
      ∀ speed, 1 / epsilon ≤ speed → cap < |faceFlux speed (epsilon ^ 2) 1 epsilon 0| := by
  let epsilon : ℝ := 1 / (4 * (cap + 1))
  have capPlus : 0 < cap + 1 := by linarith only [nonnegativeCap]
  have denominator : 0 < 4 * (cap + 1) := by positivity
  have positive : 0 < epsilon := one_div_pos.mpr denominator
  have small : epsilon ≤ 1 / 2 := by
    unfold epsilon
    exact (div_le_iff₀ denominator).mpr (by linarith only [nonnegativeCap])
  have bounds := bounded_opening_inventory_and_energy nonnegativeGravity positive small
  refine ⟨epsilon, positive, small, bounds.1, bounds.2, ?_⟩
  intro speed speedBound
  have bound := adaptive_flux_le_negative_inverse positive small speedBound
  have threshold : (-1 / 4) / epsilon = -(cap + 1) := by
    unfold epsilon
    field_simp [capPlus.ne'] <;> ring
  rw [threshold] at bound
  have absolute := neg_le_abs (faceFlux speed (epsilon ^ 2) 1 epsilon 0)
  linarith only [absolute, bound]

end GeoLean.Numerics.AdaptiveMassFluxNearVacuum
