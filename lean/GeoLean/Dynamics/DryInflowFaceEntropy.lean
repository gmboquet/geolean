import GeoLean.Dynamics.DepthIntegratedMomentumSplit
import GeoLean.Dynamics.HydrostaticMechanicalEnergyFlux

/-! Mechanical entropy of the one-face intermediate state in an opening
vacuum cell receiving a prescribed hydrostatic trace. -/
namespace GeoLean.Dynamics.DryInflowFaceEntropy

open DepthIntegratedMomentumSplit (kineticEnergy mechanicalEnergy)
open HydrostaticMechanicalEnergyFlux (twoComponentFlux)

noncomputable def massFlux (depth speed : ℝ) : ℝ :=
  depth * speed

noncomputable def axialFlux (gravity depth speed : ℝ) : ℝ :=
  depth * speed ^ 2 + gravity * depth ^ 2 / 2

noncomputable def stateEnergy (gravity bed depth axial transverse : ℝ) : ℝ :=
  mechanicalEnergy (gravity * depth ^ 2 / 2 + gravity * depth * bed) depth axial transverse

/-- Evaluate the three physical fluxes at the stationary split of the
initial rest-reservoir rarefaction into vacuum. -/
theorem rest_reservoir_fluxes (gravity bed height reservoirWave transverse : ℝ)
    (reservoir : reservoirWave ^ 2 = gravity * height) :
    let depth := 4 * height / 9
    let speed := 2 * reservoirWave / 3
    massFlux depth speed = 8 * height * reservoirWave / 27 ∧
      axialFlux gravity depth speed = 8 * gravity * height ^ 2 / 27 ∧
      twoComponentFlux 1 depth gravity bed speed transverse =
        (8 * height * reservoirWave / 27) *
          (2 * reservoirWave ^ 2 / 3 + transverse ^ 2 / 2 + gravity * bed) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold massFlux
    ring
  · unfold axialFlux
    linear_combination (16 * height / 81) * reservoir
  · unfold twoComponentFlux HydrostaticMechanicalEnergyFlux.signedFlux
    linear_combination (-32 * height * reservoirWave / 243) * reservoir

/-- The flux of axial momentum retains its even parity under reversal of
the inward velocity. Signed mass, transverse momentum, and energy reverse. -/
theorem oriented_trace_fluxes (gravity bed depth speed transverse normal : ℝ)
    (unit : normal ^ 2 = 1) :
    massFlux depth (-normal * speed) = -normal * massFlux depth speed ∧
      axialFlux gravity depth (-normal * speed) = axialFlux gravity depth speed ∧
      massFlux depth (-normal * speed) * transverse = -normal * (massFlux depth speed * transverse) ∧
      twoComponentFlux 1 depth gravity bed (-normal * speed) transverse =
        -normal * twoComponentFlux 1 depth gravity bed speed transverse := by
  have square : (-normal * speed) ^ 2 = speed ^ 2 := by
    calc
      _ = normal ^ 2 * speed ^ 2 := by ring
      _ = _ := by rw [unit, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold massFlux
    ring
  · unfold axialFlux
    rw [square]
  · unfold massFlux
    ring
  · unfold twoComponentFlux HydrostaticMechanicalEnergyFlux.signedFlux
    rw [square]
    ring

theorem vacuum_trace (gravity bed speed transverse : ℝ) :
    massFlux 0 speed = 0 ∧ axialFlux gravity 0 speed = 0 ∧
      twoComponentFlux 1 0 gravity bed speed transverse = 0 ∧ stateEnergy gravity bed 0 0 0 = 0 := by
  simp [massFlux, axialFlux, twoComponentFlux, HydrostaticMechanicalEnergyFlux.signedFlux,
    stateEnergy, mechanicalEnergy, kineticEnergy]

theorem energy_axial_orientation (gravity bed depth axial transverse normal : ℝ)
    (unit : normal ^ 2 = 1) :
    stateEnergy gravity bed depth (-normal * axial) transverse =
      stateEnergy gravity bed depth axial transverse := by
  have square : (-normal * axial) ^ 2 = axial ^ 2 := by
    calc
      _ = normal ^ 2 * axial ^ 2 := by ring
      _ = _ := by rw [unit, one_mul]
  unfold stateEnergy mechanicalEnergy kineticEnergy
  rw [square]

/-- This conserved-to-primitive identity includes vacuum, where both
momentum coordinates given by depth times velocity are zero. -/
theorem energy_from_velocity (gravity bed depth axial transverse : ℝ) :
    stateEnergy gravity bed depth (depth * axial) (depth * transverse) =
      depth * ((axial ^ 2 + transverse ^ 2) / 2 + gravity * depth / 2 + gravity * bed) := by
  by_cases dry : depth = 0
  · simp [dry, stateEnergy, mechanicalEnergy, kineticEnergy]
  · simp only [stateEnergy, mechanicalEnergy, kineticEnergy, if_neg dry]
    field_simp [dry] <;> ring

/-- Physical axial momentum includes pressure. Its impulse divided by
the admitted water gives a different intermediate velocity. -/
theorem incoming_axial_velocity (gravity depth speed weight : ℝ) (speedNonzero : speed ≠ 0) :
    weight * axialFlux gravity depth speed =
      (weight * massFlux depth speed) * (speed + gravity * depth / (2 * speed)) := by
  unfold axialFlux massFlux
  field_simp [speedNonzero] <;> ring

/-- Exact entropy defect of the one-face state, even when the representative
velocity is rounded and is no longer the exact critical speed. The transverse
kinetic energy and the constant bed term cancel in this budget. -/
theorem rounded_face_defect (gravity bed depth speed transverse weight : ℝ)
    (speedNonzero : speed ≠ 0) :
    let admitted := weight * massFlux depth speed
    stateEnergy gravity bed admitted (weight * axialFlux gravity depth speed) (admitted * transverse) -
      weight * twoComponentFlux 1 depth gravity bed speed transverse =
        admitted * (gravity * depth / 2) *
          (weight * speed - 1 + gravity * depth / (4 * speed ^ 2)) := by
  dsimp only
  rw [incoming_axial_velocity gravity depth speed weight speedNonzero, energy_from_velocity]
  unfold massFlux twoComponentFlux HydrostaticMechanicalEnergyFlux.signedFlux
  field_simp [speedNonzero] <;> ring

theorem rounded_face_entropy (gravity bed depth speed transverse weight : ℝ)
    (gravityNonnegative : 0 ≤ gravity) (depthNonnegative : 0 ≤ depth)
    (speedPositive : 0 < speed) (weightNonnegative : 0 ≤ weight)
    (guard : weight * speed + gravity * depth / (4 * speed ^ 2) ≤ 1) :
    let admitted := weight * massFlux depth speed
    stateEnergy gravity bed admitted (weight * axialFlux gravity depth speed) (admitted * transverse) ≤
      weight * twoComponentFlux 1 depth gravity bed speed transverse := by
  dsimp only
  apply sub_nonpos.mp
  rw [rounded_face_defect gravity bed depth speed transverse weight speedPositive.ne']
  have massNonnegative : 0 ≤ weight * massFlux depth speed := by
    unfold massFlux
    positivity
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg massNonnegative
      (div_nonneg (mul_nonneg gravityNonnegative depthNonnegative) (by norm_num)))
    (by linarith only [guard])

theorem critical_face_defect (gravity bed depth speed transverse weight : ℝ)
    (speedNonzero : speed ≠ 0) (critical : speed ^ 2 = gravity * depth) :
    let admitted := weight * massFlux depth speed
    stateEnergy gravity bed admitted (weight * axialFlux gravity depth speed) (admitted * transverse) -
      weight * twoComponentFlux 1 depth gravity bed speed transverse =
        admitted * speed ^ 2 * (weight * speed / 2 - 3 / 8) := by
  dsimp only
  rw [rounded_face_defect gravity bed depth speed transverse weight speedNonzero, ← critical]
  field_simp [speedNonzero] <;> ring

/-- For a critical incoming trace the one-face intermediate is entropy
admissible if the weight times the trace speed is at most three quarters. -/
theorem critical_face_entropy (gravity bed depth speed transverse weight : ℝ)
    (depthNonnegative : 0 ≤ depth) (speedPositive : 0 < speed) (weightNonnegative : 0 ≤ weight)
    (critical : speed ^ 2 = gravity * depth) (guard : weight * speed ≤ 3 / 4) :
    let admitted := weight * massFlux depth speed
    stateEnergy gravity bed admitted (weight * axialFlux gravity depth speed) (admitted * transverse) ≤
      weight * twoComponentFlux 1 depth gravity bed speed transverse := by
  dsimp only
  apply sub_nonpos.mp
  rw [critical_face_defect gravity bed depth speed transverse weight speedPositive.ne' critical]
  have factor : 0 ≤ weight * massFlux depth speed * speed ^ 2 := by
    unfold massFlux
    positivity
  exact mul_nonpos_of_nonneg_of_nonpos factor (by linarith only [guard])

private theorem reciprocal_face_weight {speed alpha : ℝ}
    (alphaPositive : 0 < alpha) (speedBound : 2 * speed ≤ alpha) :
    (1 / alpha) * speed ≤ 1 / 2 := by
  have half : speed / alpha ≤ (1 : ℝ) / 2 :=
    (div_le_iff₀ alphaPositive).2 (by linarith only [speedBound])
  simpa only [one_div, div_eq_mul_inv, mul_comm] using half

/-- A squared guard keeps the rounded speed from losing the pressure
margin in the entropy certificate. Both conditions are rational tests. -/
theorem rounded_cfl_intermediate (gravity bed depth speed transverse alpha : ℝ)
    (gravityNonnegative : 0 ≤ gravity) (depthNonnegative : 0 ≤ depth)
    (speedPositive : 0 < speed) (speedBound : 2 * speed ≤ alpha)
    (pressureGuard : gravity * depth ≤ 2 * speed ^ 2) :
    let admitted := (1 / alpha) * massFlux depth speed
    stateEnergy gravity bed admitted ((1 / alpha) * axialFlux gravity depth speed) (admitted * transverse) ≤
      (1 / alpha) * twoComponentFlux 1 depth gravity bed speed transverse := by
  have alphaPositive : 0 < alpha := lt_of_lt_of_le (by positivity) speedBound
  have advective := reciprocal_face_weight alphaPositive speedBound
  have pressure : gravity * depth / (4 * speed ^ 2) ≤ (1 : ℝ) / 2 :=
    (div_le_iff₀ (by positivity)).2 (by nlinarith only [pressureGuard])
  exact rounded_face_entropy gravity bed depth speed transverse (1 / alpha) gravityNonnegative
    depthNonnegative speedPositive (div_nonneg zero_le_one alphaPositive.le)
    (by linarith only [advective, pressure])

/-- In the opening convex decomposition, the weight here is the reciprocal
of the face speed. A bound of twice the critical velocity suffices for this
face. Other faces, cell mixture weights, and sources have separate premises. -/
theorem critical_cfl_intermediate (gravity bed depth speed transverse alpha : ℝ)
    (depthNonnegative : 0 ≤ depth) (speedPositive : 0 < speed)
    (speedBound : 2 * speed ≤ alpha) (critical : speed ^ 2 = gravity * depth) :
    let admitted := (1 / alpha) * massFlux depth speed
    stateEnergy gravity bed admitted ((1 / alpha) * axialFlux gravity depth speed) (admitted * transverse) ≤
      (1 / alpha) * twoComponentFlux 1 depth gravity bed speed transverse := by
  have alphaPositive : 0 < alpha := lt_of_lt_of_le (by positivity) speedBound
  have guard : (1 / alpha) * speed ≤ 3 / 4 :=
    (reciprocal_face_weight alphaPositive speedBound).trans (by norm_num)
  exact critical_face_entropy gravity bed depth speed transverse (1 / alpha) depthNonnegative speedPositive
    (div_nonneg zero_le_one alphaPositive.le) critical guard

#print axioms rest_reservoir_fluxes
#print axioms oriented_trace_fluxes
#print axioms vacuum_trace
#print axioms incoming_axial_velocity
#print axioms rounded_face_defect
#print axioms rounded_face_entropy
#print axioms critical_face_defect
#print axioms rounded_cfl_intermediate
#print axioms critical_cfl_intermediate

end GeoLean.Dynamics.DryInflowFaceEntropy
