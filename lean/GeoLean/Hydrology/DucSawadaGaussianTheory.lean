import GeoLean.Hydrology.DucSawada2023Efficiency
import GeoLean.Statistics.GaussianConditionalRegression

/-!
# The Gaussian error-model derivation in Duc and Sawada (2023)

Printed p. 1833, Eqs. (31)–(35). The Gaussian sample is ordered as
(observation, simulation). The original covariance matrix has the opposite
coordinate order. The density theorem applies in the nonsingular regime.
-/

namespace GeoLean.Hydrology.DucSawadaGaussianTheory

open MeasureTheory ProbabilityTheory
open GeoLean.Statistics.AffineErrorMoments
open GeoLean.Statistics.GaussianConditionalRegression
open GeoLean.Hydrology.DucSawada2023Efficiency
open scoped MeasureTheory

noncomputable section

/-- The simulated response has the conditional law in Eq. (32). Subtracting
its conditional mean gives the independent Gaussian residual in Eq. (33). -/
theorem equations_31_to_33 (p : Parameters) :
    (∀ᵐ observation ∂p.jointMeasure.fst,
      condDistrib Prod.snd Prod.fst p.jointMeasure observation =
        gaussianReal (p.responseMean + p.correlation * p.responseStd / p.observationStd *
          (observation - p.observationMean)) p.conditionalVariance) ∧
    p.jointMeasure.map p.residual = gaussianReal 0 p.conditionalVariance ∧
    IndepFun Prod.fst p.residual p.jointMeasure ∧
    Prod.snd = received p.slope p.intercept Prod.fst p.residual := by
  refine ⟨p.condDistrib_eq_gaussianReal, p.residual_law, p.observation_indep_residual, ?_⟩
  funext z
  simp only [received, Pi.add_apply, Parameters.residual, p.conditionalMean_affine]
  ring

theorem observation_memLp (p : Parameters) : MemLp Prod.fst 2 p.jointMeasure := by
  have h : MemLp id 2 p.jointMeasure.fst := by
    rw [p.jointMeasure_fst]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).1 h

theorem residual_memLp (p : Parameters) : MemLp p.residual 2 p.jointMeasure := by
  have h : MemLp id 2 (p.jointMeasure.map p.residual) := by
    rw [p.residual_law]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    p.measurable_residual.aemeasurable).1 h

theorem residual_mean_zero (p : Parameters) :
    (∫ z, p.residual z ∂p.jointMeasure) = 0 := by
  change (∫ z, id (p.residual z) ∂p.jointMeasure) = 0
  rw [← integral_map p.measurable_residual.aemeasurable measurable_id.aestronglyMeasurable,
    p.residual_law]
  exact integral_id_gaussianReal

/-- The covariance and variance in Eqs. (34)–(35) are moments of the
specified joint law, with the simulated residual removed from the cross term. -/
theorem equations_34_and_35 (p : Parameters) :
    variance Prod.fst p.jointMeasure = p.observationStd ^ 2 ∧
    variance p.residual p.jointMeasure = (1 - p.correlation ^ 2) * p.responseStd ^ 2 ∧
    covariance Prod.snd Prod.fst p.jointMeasure =
      p.correlation * p.responseStd * p.observationStd ∧
    variance Prod.snd p.jointMeasure = p.responseStd ^ 2 := by
  have ho : variance Prod.fst p.jointMeasure = p.observationStd ^ 2 := by
    change variance (id ∘ Prod.fst) p.jointMeasure = _
    rw [← variance_map (X := id) measurable_id.aemeasurable measurable_fst.aemeasurable,
      show p.jointMeasure.map Prod.fst = p.jointMeasure.fst from rfl, p.jointMeasure_fst,
      variance_id_gaussianReal]
    rfl
  have he : variance p.residual p.jointMeasure = (1 - p.correlation ^ 2) * p.responseStd ^ 2 := by
    change variance (id ∘ p.residual) p.jointMeasure = _
    rw [← variance_map (X := id) measurable_id.aemeasurable p.measurable_residual.aemeasurable,
      p.residual_law, variance_id_gaussianReal]
    rfl
  have huncorrelated := p.observation_indep_residual.covariance_eq_zero
    (observation_memLp p) (residual_memLp p)
  refine ⟨ho, he, ?_, ?_⟩
  · rw [(equations_31_to_33 p).2.2.2, covariance_received _ _
        (observation_memLp p) (residual_memLp p) huncorrelated, ho, Parameters.slope]
    field_simp [p.observationStd_pos.ne']
  · rw [(equations_31_to_33 p).2.2.2, variance_received _ _
        (observation_memLp p) (residual_memLp p) huncorrelated, ho, he, Parameters.slope]
    field_simp [p.observationStd_pos.ne']
    ring

/-- With nonzero gain the Gaussian error law supplies the hypotheses for
the rescaled-series generalized NSE. -/
theorem gaussian_generalized_nse (p : Parameters) (hgain : p.slope ≠ 0) :
    generalizedNse p.slope p.intercept (p.observationStd ^ 2)
        ((1 - p.correlation ^ 2) * p.responseStd ^ 2) =
      1 - (∫ z : ℝ × ℝ, (z.2 / p.slope - z.1)^2 ∂p.jointMeasure) / p.observationStd ^ 2 := by
  obtain ⟨ho, he, _, _⟩ := equations_34_and_35 p
  have huncorrelated := p.observation_indep_residual.covariance_eq_zero
    (observation_memLp p) (residual_memLp p)
  have h := generalized_nse_eq_rescaled_series Prod.fst p.residual p.slope p.intercept hgain
    (observation_memLp p) (residual_memLp p) (residual_mean_zero p) huncorrelated
  rw [ho, he, ← (equations_31_to_33 p).2.2.2] at h
  exact h

theorem gaussian_efficiency_upper_curves (p : Parameters) (hgain : p.slope ≠ 0) :
    let v := p.observationStd ^ 2
    let e := (1 - p.correlation ^ 2) * p.responseStd ^ 2
    generalizedNse p.slope p.intercept v e ≤ 2 - 1 / p.correlation ^ 2 ∧
    1 / (1 + randomNoiseRatio p.slope v e) = p.correlation ^ 2 := by
  obtain ⟨ho, he, hcov, hvar⟩ := equations_34_and_35 p
  have huncorrelated := p.observation_indep_residual.covariance_eq_zero
    (observation_memLp p) (residual_memLp p)
  have hv : 0 < variance Prod.fst p.jointMeasure := by
    rw [ho]
    exact sq_pos_of_pos p.observationStd_pos
  have h := mixed_model_efficiency Prod.fst p.residual p.slope p.intercept hgain
    (observation_memLp p) (residual_memLp p) (residual_mean_zero p) hv huncorrelated
  have corr_eq : p.correlation * p.responseStd * p.observationStd /
      (p.responseStd * p.observationStd) = p.correlation := by
    field_simp [p.observationStd_pos.ne', p.responseStd_pos.ne']
  dsimp only at h
  rw [← (equations_31_to_33 p).2.2.2, ho, he, hcov, hvar,
    Real.sqrt_sq p.observationStd_pos.le, Real.sqrt_sq p.responseStd_pos.le, corr_eq] at h
  exact h.2

/-- The NDE of Eq. (47) retains the systematic offset and random variance. -/
def generalizedNde (gain bias observationVariance residualVariance : ℝ) : ℝ :=
  1 / (1 + (bias ^ 2 + residualVariance) / (gain ^ 2 * observationVariance))

theorem equation_47 (gain bias v e : ℝ) (hg : gain ≠ 0) (hv : 0 < v) (he : 0 ≤ e) :
    generalizedNde gain bias v e = gain ^ 2 * v / (gain ^ 2 * v + bias ^ 2 + e) := by
  have hs : 0 < gain ^ 2 * v := mul_pos (sq_pos_of_ne_zero hg) hv
  have hden : 0 < gain ^ 2 * v + bias ^ 2 + e := by positivity
  have hden' : 0 < 1 + (bias ^ 2 + e) / (gain ^ 2 * v) := by positivity
  unfold generalizedNde
  field_simp [hs.ne', hden.ne', hden'.ne']
  ring

/-- The full score passes the one-half threshold exactly when total error
power fits within the signal power. -/
theorem nde_half_iff (gain bias v e : ℝ) (hg : gain ≠ 0) (hv : 0 < v) (he : 0 ≤ e) :
    1 / 2 ≤ generalizedNde gain bias v e ↔ bias ^ 2 + e ≤ gain ^ 2 * v := by
  have hs : 0 < gain ^ 2 * v := mul_pos (sq_pos_of_ne_zero hg) hv
  have hden : 0 < gain ^ 2 * v + bias ^ 2 + e := by positivity
  rw [equation_47 gain bias v e hg hv he, le_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Correlation above the Eq. (24) cutoff can coexist with a full NDE
below one half when the additive offset is present. -/
theorem correlation_cutoff_insufficient_for_full_nde :
    let ρ := Real.sqrt (2 / 3)
    1 / Real.sqrt 2 < ρ ∧ ρ ^ 2 = 1 / (1 + randomNoiseRatio 1 1 (1 / 2)) ∧
      generalizedNde 1 2 1 (1 / 2) < 1 / 2 := by
  have hleft : (1 / Real.sqrt (2 : ℝ)) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  have hright : (Real.sqrt (2 / 3)) ^ 2 = (2 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨Real.lt_sqrt_of_sq_lt (by rw [hleft]; norm_num), ?_, ?_⟩
  · rw [hright]
    norm_num [randomNoiseRatio]
  · norm_num [generalizedNde]

end

end GeoLean.Hydrology.DucSawadaGaussianTheory
