import Mathlib.Tactic

/-!
# R032 tsunami forecast NRMS, printed Methods equation (12)

The paper's physical PDF page 14 divides the Euclidean norm of observed-minus-
simulated tsunami amplitudes by the Euclidean norm of observed-minus-mean
amplitudes. The finite-index expression below makes the paper's nonzero
denominator regime explicit. The theorem checks that a common positive unit
conversion, such as metres to centimetres, leaves NRMS unchanged. It does
not validate the forecast propagation, gauge corrections, or held-out split.
-/

namespace GeoLean.Statistics.R032TsunamiNRMS

variable {n : ℕ}

noncomputable def observationMean (observed : Fin n → ℝ) : ℝ :=
  (∑ i, observed i) / n

noncomputable def residualEnergy
    (observed simulated : Fin n → ℝ) : ℝ :=
  ∑ i, (observed i - simulated i) ^ 2

noncomputable def observedSpreadEnergy
    (observed : Fin n → ℝ) : ℝ :=
  ∑ i, (observed i - observationMean observed) ^ 2

noncomputable def nrms
    (observed simulated : Fin n → ℝ) : ℝ :=
  Real.sqrt (residualEnergy observed simulated) /
    Real.sqrt (observedSpreadEnergy observed)

theorem observationMean_scale (scale : ℝ) (observed : Fin n → ℝ) :
    observationMean (fun i => scale * observed i) =
      scale * observationMean observed := by
  unfold observationMean
  rw [← Finset.mul_sum]
  ring

theorem residualEnergy_scale
    (scale : ℝ) (observed simulated : Fin n → ℝ) :
    residualEnergy (fun i => scale * observed i)
      (fun i => scale * simulated i) =
      scale ^ 2 * residualEnergy observed simulated := by
  unfold residualEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem observedSpreadEnergy_scale
    (scale : ℝ) (observed : Fin n → ℝ) :
    observedSpreadEnergy (fun i => scale * observed i) =
      scale ^ 2 * observedSpreadEnergy observed := by
  unfold observedSpreadEnergy
  rw [observationMean_scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem nrms_common_amplitude_unit_invariant
    (scale : ℝ) (observed simulated : Fin n → ℝ)
    (scalePositive : 0 < scale)
    (nonconstantObservations : 0 < observedSpreadEnergy observed) :
    nrms (fun i => scale * observed i)
      (fun i => scale * simulated i) = nrms observed simulated := by
  unfold nrms
  rw [residualEnergy_scale, observedSpreadEnergy_scale]
  rw [Real.sqrt_mul (sq_nonneg scale),
      Real.sqrt_mul (sq_nonneg scale)]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos scalePositive]
  have denominatorNonzero : Real.sqrt (observedSpreadEnergy observed) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 nonconstantObservations)
  field_simp [ne_of_gt scalePositive, denominatorNonzero]

#print axioms observationMean_scale
#print axioms residualEnergy_scale
#print axioms observedSpreadEnergy_scale
#print axioms nrms_common_amplitude_unit_invariant

end GeoLean.Statistics.R032TsunamiNRMS
