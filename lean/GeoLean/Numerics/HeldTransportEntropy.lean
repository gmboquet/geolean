import GeoLean.Numerics.SignedReachEntropy

/-! Mechanical energy along a held affine transport step. A shortened
span uses the same opening state and signed face rates. -/
namespace GeoLean.Numerics.HeldTransportEntropy

open GeoLean.Dynamics.DepthIntegratedMomentumSplit (mechanicalEnergy kineticEnergy)
open GeoLean.Dynamics.DryInflowFaceEntropy (stateEnergy energy_from_velocity)

noncomputable def affineDepth (depth depthRate span : ℝ) : ℝ :=
  depth + span * depthRate

noncomputable def wetEnergySlope (gravity bed depth axial transverse depthRate axialRate transverseRate : ℝ) : ℝ :=
  gravity * (depth + bed) * depthRate + axial * axialRate + transverse * transverseRate -
    depthRate * (axial ^ 2 + transverse ^ 2) / 2

noncomputable def hydrostaticCurvature (gravity depthRate : ℝ) : ℝ :=
  gravity * depthRate ^ 2 / 2

noncomputable def momentumCurvature (axial transverse depthRate axialRate transverseRate : ℝ) : ℝ :=
  ((axialRate - axial * depthRate) ^ 2 + (transverseRate - transverse * depthRate) ^ 2) / 2

noncomputable def normalizedResidual (depth depthRate linear storage shear span : ℝ) : ℝ :=
  linear + storage * span + shear * (span / affineDepth depth depthRate span)

/-- Exact conservative increment including both momentum components
and the signed, datum-dependent bed contribution. -/
theorem wet_energy_increment
    (gravity bed depth axial transverse depthRate axialRate transverseRate span : ℝ)
    (wetOpening : 0 < depth) (wetClosing : 0 < affineDepth depth depthRate span) :
    stateEnergy gravity bed (affineDepth depth depthRate span)
        (depth * axial + span * axialRate) (depth * transverse + span * transverseRate) -
      stateEnergy gravity bed depth (depth * axial) (depth * transverse) =
    span * normalizedResidual depth depthRate
      (wetEnergySlope gravity bed depth axial transverse depthRate axialRate transverseRate)
      (hydrostaticCurvature gravity depthRate)
      (momentumCurvature axial transverse depthRate axialRate transverseRate) span := by
  unfold affineDepth at wetClosing
  simp only [affineDepth, stateEnergy, mechanicalEnergy, kineticEnergy, if_neg wetOpening.ne', if_neg wetClosing.ne']
  unfold normalizedResidual affineDepth wetEnergySlope hydrostaticCurvature momentumCurvature
  field_simp [wetOpening.ne', wetClosing.ne'] <;> ring

/-- A newly wet vacuum has a finite directional kinetic slope. -/
theorem vacuum_gains_energy
    (gravity bed depthRate axialRate transverseRate span : ℝ)
    (arrivingWater : 0 < depthRate) (positiveSpan : 0 < span) :
    stateEnergy gravity bed (span * depthRate) (span * axialRate) (span * transverseRate) =
      span * ((axialRate ^ 2 + transverseRate ^ 2) / (2 * depthRate) +
        gravity * bed * depthRate + span * hydrostaticCurvature gravity depthRate) := by
  have wetClosing : span * depthRate ≠ 0 := (mul_pos positiveSpan arrivingWater).ne'
  simp only [stateEnergy, mechanicalEnergy, kineticEnergy, if_neg wetClosing, hydrostaticCurvature]
  field_simp [positiveSpan.ne', arrivingWater.ne'] <;> ring

/-- A wet cell reaching vacuum has the two affine momentum rates of
the disappearing water carrier. Its zero-shear limit avoids a quotient
by the final depth. -/
theorem wet_to_vacuum_energy_increment
    (gravity bed depth axial transverse depthRate span : ℝ)
    (dry : depth + span * depthRate = 0) :
    stateEnergy gravity bed 0 0 0 -
      stateEnergy gravity bed depth (depth * axial) (depth * transverse) =
    span * (wetEnergySlope gravity bed depth axial transverse depthRate
      (axial * depthRate) (transverse * depthRate) + span * hydrostaticCurvature gravity depthRate) := by
  rw [energy_from_velocity gravity bed depth axial transverse]
  simp only [stateEnergy, mechanicalEnergy, kineticEnergy, if_pos rfl, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, zero_mul, zero_div, zero_add]
  unfold wetEnergySlope hydrostaticCurvature
  linear_combination
    (-(axial ^ 2 + transverse ^ 2) / 2 - gravity * bed - gravity * (depth + span * depthRate) / 2) * dry

/-- Positive opening depth makes the time to depth ratio monotone even
when the held water rate is negative. Both denominators must be wet. -/
theorem time_over_depth_mono {depth depthRate first last : ℝ}
    (openingNonnegative : 0 ≤ depth) (ordered : first ≤ last)
    (wetFirst : 0 < affineDepth depth depthRate first)
    (wetLast : 0 < affineDepth depth depthRate last) :
    first / affineDepth depth depthRate first ≤ last / affineDepth depth depthRate last := by
  apply (div_le_div_iff₀ wetFirst wetLast).mpr
  unfold affineDepth
  nlinarith only [mul_nonneg openingNonnegative (sub_nonneg.mpr ordered)]

theorem normalized_residual_mono {depth depthRate linear storage shear first last : ℝ}
    (openingNonnegative : 0 ≤ depth) (ordered : first ≤ last)
    (storageNonnegative : 0 ≤ storage) (shearNonnegative : 0 ≤ shear)
    (wetFirst : 0 < affineDepth depth depthRate first)
    (wetLast : 0 < affineDepth depth depthRate last) :
    normalizedResidual depth depthRate linear storage shear first ≤
      normalizedResidual depth depthRate linear storage shear last := by
  unfold normalizedResidual
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left ordered storageNonnegative) _)
    (mul_le_mul_of_nonneg_left (time_over_depth_mono openingNonnegative ordered wetFirst wetLast) shearNonnegative)

/-- A constant depth floor supplies a sufficient span cap. The sharp
residual root can admit a longer span. -/
theorem nonincrease_at_depth_floor {depth depthRate linear storage shear span floor : ℝ}
    (spanNonnegative : 0 ≤ span) (floorPositive : 0 < floor)
    (floorBound : floor ≤ affineDepth depth depthRate span)
    (shearNonnegative : 0 ≤ shear)
    (stepBound : linear + span * (storage + shear / floor) ≤ 0) :
    span * normalizedResidual depth depthRate linear storage shear span ≤ 0 := by
  have ratio : span / affineDepth depth depthRate span ≤ span / floor :=
    div_le_div_of_nonneg_left spanNonnegative floorPositive floorBound
  have bound : normalizedResidual depth depthRate linear storage shear span ≤
      linear + span * (storage + shear / floor) := by
    unfold normalizedResidual
    calc
      _ ≤ linear + storage * span + shear * (span / floor) :=
        add_le_add_left (mul_le_mul_of_nonneg_left ratio shearNonnegative) _
      _ = _ := by ring
  exact mul_nonpos_of_nonneg_of_nonpos spanNonnegative (bound.trans stepBound)

/-- If the initial signed derivative cannot dissipate, a positive
realized defect persists at positive shortened spans with wet
denominators and the same held opening and face rates. -/
theorem positive_residual_persists_if_slope_nonnegative
    {depth depthRate linear storage shear first last : ℝ}
    (positiveFirst : 0 < first)
    (wetFirst : 0 < affineDepth depth depthRate first)
    (slopeNonnegative : 0 ≤ linear) (storageNonnegative : 0 ≤ storage) (shearNonnegative : 0 ≤ shear)
    (realized : 0 < last * normalizedResidual depth depthRate linear storage shear last) :
    0 < first * normalizedResidual depth depthRate linear storage shear first := by
  have nonlinearOrSlope : 0 < linear ∨ 0 < storage ∨ 0 < shear := by
    by_contra! none
    have lzero : linear = 0 := le_antisymm none.1 slopeNonnegative
    have szero : storage = 0 := le_antisymm none.2.1 storageNonnegative
    have dzero : shear = 0 := le_antisymm none.2.2 shearNonnegative
    simp [normalizedResidual, lzero, szero, dzero] at realized
  have storageTerm := mul_nonneg storageNonnegative positiveFirst.le
  have shearTerm := mul_nonneg shearNonnegative (div_nonneg positiveFirst.le wetFirst.le)
  apply mul_pos positiveFirst
  unfold normalizedResidual
  rcases nonlinearOrSlope with slope | storagePositive | shearPositive
  · linarith only [slope, storageTerm, shearTerm]
  · linarith only [slopeNonnegative, mul_pos storagePositive positiveFirst, shearTerm]
  · linarith only [slopeNonnegative, storageTerm, mul_pos shearPositive (div_pos positiveFirst wetFirst)]

/-- Exact closing vacuum forces the transverse and axial rates to
match the disappearing carrier when the span is positive. -/
theorem terminal_vacuum_rates {depth axial transverse depthRate axialRate transverseRate span : ℝ}
    (spanNonzero : span ≠ 0) (dry : depth + span * depthRate = 0)
    (dryAxial : depth * axial + span * axialRate = 0)
    (dryTransverse : depth * transverse + span * transverseRate = 0) :
    axialRate = axial * depthRate ∧ transverseRate = transverse * depthRate := by
  have east : span * (axialRate - axial * depthRate) = 0 := by
    linear_combination dryAxial - axial * dry
  have north : span * (transverseRate - transverse * depthRate) = 0 := by
    linear_combination dryTransverse - transverse * dry
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp east).resolve_left spanNonzero),
    sub_eq_zero.mp ((mul_eq_zero.mp north).resolve_left spanNonzero)⟩

/-- Adding the signed outward entropy flux changes only the linear
term. Applying the plan area to the other terms recovers the extensive
native cell audit. -/
theorem extensive_residual {depth depthRate linear storage shear span area outward before after : ℝ}
    (increment : after - before = span * normalizedResidual depth depthRate linear storage shear span) :
    area * (after - before) + span * outward =
      span * normalizedResidual depth depthRate (area * linear + outward) (area * storage) (area * shear) span := by
  rw [increment]
  unfold normalizedResidual
  ring

#print axioms terminal_vacuum_rates
#print axioms extensive_residual
#print axioms wet_energy_increment
#print axioms vacuum_gains_energy
#print axioms wet_to_vacuum_energy_increment
#print axioms normalized_residual_mono
#print axioms nonincrease_at_depth_floor
#print axioms positive_residual_persists_if_slope_nonnegative

end GeoLean.Numerics.HeldTransportEntropy
