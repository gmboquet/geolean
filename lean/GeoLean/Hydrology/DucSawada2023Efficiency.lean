import GeoLean.Statistics.ForecastEfficiency
import GeoLean.Statistics.AffineErrorMoments
import Mathlib.Topology.Algebra.Order.Field

/-!
# Duc and Sawada (2023), signal-processing efficiency

Original DOI 10.5194/hess-27-1827-2023. The deterministic sample
decomposition and the population error model have separate hypotheses.
For the latter the observations and residual are square-integrable,
the residual is centered and it is uncorrelated with the observations.
-/

namespace GeoLean.Hydrology.DucSawada2023Efficiency

open MeasureTheory ProbabilityTheory Filter GeoLean.Statistics
open scoped Topology

/-- Eqs. (1) and (5) agree for the same nondegenerate paired record. -/
theorem nse_eq_paper_equation_five {Index : Type*} [Fintype Index] [Nonempty Index]
    (simulation observation : Index → ℝ)
    (hs : 0 < ForecastEfficiency.variance simulation)
    (ho : 0 < ForecastEfficiency.variance observation)
    (hne : ForecastEfficiency.mean observation ≠ 0) :
    let α := ForecastEfficiency.standardDeviation simulation /
      ForecastEfficiency.standardDeviation observation
    let β := ForecastEfficiency.mean simulation / ForecastEfficiency.mean observation
    let cv := ForecastEfficiency.standardDeviation observation / ForecastEfficiency.mean observation
    ForecastEfficiency.nse simulation observation =
      2 * α * ForecastEfficiency.pearson simulation observation - α^2 - (β - 1)^2 / cv^2 :=
  ForecastEfficiency.nse_eq_moment_ratios simulation observation hs ho hne

open GeoLean.Statistics.AffineErrorMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Eqs. (7)–(10). This is the usual NSE under the additive error model. -/
theorem additive_nse (observation residual : Ω → ℝ) (bias : ℝ)
    (hobs : MemLp observation 2 μ) (herr : MemLp residual 2 μ)
    (hmean : (∫ ω, residual ω ∂μ) = 0)
    (huncorrelated : covariance observation residual μ = 0) :
    1 - (∫ ω, (received 1 bias observation residual ω - observation ω)^2 ∂μ) /
      variance observation μ = 1 - (bias^2 + variance residual μ) / variance observation μ := by
  rw [mse_received 1 bias hobs herr hmean huncorrelated]
  simp [add_comm]

/-- The random noise-to-signal ratio in Eq. (41), with the gain included in
the signal power. The scientific domain for use has nonzero gain and
positive observation variance. -/
noncomputable def randomNoiseRatio (gain observationVariance residualVariance : ℝ) : ℝ :=
  residualVariance / (gain^2 * observationVariance)

noncomputable def generalizedNse (gain bias observationVariance residualVariance : ℝ) : ℝ :=
  1 - (bias^2 + residualVariance) / (gain^2 * observationVariance)

/-- Eq. (43). Apply the same change of units to the observation variance
and residual variance as to their respective series. -/
theorem random_noise_ratio_affine_invariance
    (gain observationVariance residualVariance observationScale simulationScale : ℝ)
    (hobsScale : observationScale ≠ 0) (hsimScale : simulationScale ≠ 0) :
    randomNoiseRatio (simulationScale * gain / observationScale)
        (observationScale^2 * observationVariance) (simulationScale^2 * residualVariance) =
      randomNoiseRatio gain observationVariance residualVariance := by
  have hdenom :
      (simulationScale * gain / observationScale)^2 *
        (observationScale^2 * observationVariance) =
      simulationScale^2 * (gain^2 * observationVariance) := by
    field_simp [hobsScale]
  unfold randomNoiseRatio
  rw [hdenom, mul_div_mul_left _ _ (pow_ne_zero 2 hsimScale)]

/-- Eq. (45) in observation units. Correcting the multiplicative error
scales the squared residual by the square of the gain. -/
theorem generalized_nse_eq_rescaled_series
    (observation residual : Ω → ℝ) (gain bias : ℝ) (hgain : gain ≠ 0)
    (hobs : MemLp observation 2 μ) (herr : MemLp residual 2 μ)
    (hmean : (∫ ω, residual ω ∂μ) = 0)
    (huncorrelated : covariance observation residual μ = 0) :
    generalizedNse gain bias (variance observation μ) (variance residual μ) =
      1 - (∫ ω, (received gain bias observation residual ω / gain - observation ω)^2 ∂μ) /
        variance observation μ := by
  have hsquare (ω : Ω) :
      (received gain bias observation residual ω / gain - observation ω)^2 =
        (received 1 bias observation residual ω - observation ω)^2 / gain^2 := by
    simp only [received, Pi.add_apply]
    field_simp [hgain]
    ring
  simp_rw [hsquare]
  rw [integral_div, mse_received 1 bias hobs herr hmean huncorrelated]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add]
  rw [generalizedNse, div_div, add_comm (variance residual μ)]

/-- Eq. (46) and the corresponding zero-bias NDE expression from the
actual covariance and variance of the mixed error model. -/
theorem upper_efficiencies_eq_correlation
    (observation residual : Ω → ℝ) (gain bias : ℝ) (hgain : gain ≠ 0)
    (hobs : MemLp observation 2 μ) (herr : MemLp residual 2 μ)
    (hvariance : 0 < variance observation μ)
    (huncorrelated : covariance observation residual μ = 0) :
    let simulation := received gain bias observation residual
    let ρ := covariance simulation observation μ /
      (Real.sqrt (variance simulation μ) * Real.sqrt (variance observation μ))
    let ratio := randomNoiseRatio gain (variance observation μ) (variance residual μ)
    1 - ratio = 2 - 1 / ρ^2 ∧ 1 / (1 + ratio) = ρ^2 := by
  let s := received gain bias observation residual
  let v := variance observation μ
  let e := variance residual μ
  have hv : 0 < v := hvariance
  have hvar : variance s μ = gain^2 * v + e :=
    variance_received gain bias hobs herr huncorrelated
  have hcov : covariance s observation μ = gain * v :=
    covariance_received gain bias hobs herr huncorrelated
  have hsignal : 0 < gain^2 * v := mul_pos (sq_pos_of_ne_zero hgain) hv
  have htotal : 0 < gain^2 * v + e :=
    add_pos_of_pos_of_nonneg hsignal (variance_nonneg residual μ)
  have hρ : (covariance s observation μ /
      (Real.sqrt (variance s μ) * Real.sqrt v))^2 = gain^2 * v / (gain^2 * v + e) := by
    rw [hcov, hvar, div_pow, mul_pow, mul_pow, Real.sq_sqrt htotal.le, Real.sq_sqrt hv.le]
    field_simp [htotal.ne', hv.ne']
  change 1 - randomNoiseRatio gain v e = 2 -
      1 / (covariance s observation μ / (Real.sqrt (variance s μ) * Real.sqrt v))^2 ∧
    1 / (1 + randomNoiseRatio gain v e) =
      (covariance s observation μ / (Real.sqrt (variance s μ) * Real.sqrt v))^2
  rw [hρ]
  unfold randomNoiseRatio
  constructor
  · field_simp [hsignal.ne', htotal.ne']
    ring
  · field_simp [hsignal.ne', htotal.ne']

/-- Zero correlation is a singular limit of the generalized upper NSE.
The statement uses the extended behavior via a filter, without assigning
a real value to a formula outside its scientific domain. -/
theorem upper_nse_tendsto_atBot :
    Tendsto (fun ρ : ℝ => 2 - 1 / ρ^2) (𝓝[>] (0 : ℝ)) atBot := by
  have hsquare : Tendsto (fun ρ : ℝ => (ρ⁻¹)^2) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
  have hlin : Tendsto (fun v : ℝ => 2 - v) atTop atBot := by
    refine tendsto_atBot.2 ?_
    intro bound
    filter_upwards [eventually_ge_atTop (2 - bound)] with x hx
    linarith
  simpa only [Function.comp_def, inv_pow, one_div] using hlin.comp hsquare

/-- The random-only score is an upper bound on the generalized NSE.
Equality requires zero systematic offset in the nondegenerate regime. -/
theorem generalized_nse_upper_bound (gain bias observationVariance residualVariance : ℝ)
    (hgain : gain ≠ 0) (hvar : 0 < observationVariance) :
    generalizedNse gain bias observationVariance residualVariance ≤
      1 - randomNoiseRatio gain observationVariance residualVariance := by
  have hdenom : 0 < gain^2 * observationVariance :=
    mul_pos (sq_pos_of_ne_zero hgain) hvar
  unfold generalizedNse randomNoiseRatio
  have hratio := div_le_div_of_nonneg_right
    (show residualVariance ≤ bias^2 + residualVariance by linarith [sq_nonneg bias])
    hdenom.le
  linarith

/-- The archive's positive-correlation KGE curve assigns the unbiased mean
component explicitly. Its algebraic expression then agrees with Eq. (48).
-/
theorem upper_kge_curve (correlation : ℝ) :
    ForecastEfficiency.kgeComponents correlation (1 / correlation) 1 =
      1 - Real.sqrt ((correlation - 1)^2 + (1 / correlation - 1)^2) := by
  simp [ForecastEfficiency.kgeComponents]

/-- The mixed-model theorem composes the normalized ensemble error with
the random-noise upper bound and its correlation formula. -/
theorem mixed_model_efficiency (observation residual : Ω → ℝ)
    (gain bias : ℝ) (hgain : gain ≠ 0)
    (hobs : MemLp observation 2 μ) (herr : MemLp residual 2 μ)
    (hmean : (∫ ω, residual ω ∂μ) = 0)
    (hvariance : 0 < variance observation μ)
    (huncorrelated : covariance observation residual μ = 0) :
    let simulation := received gain bias observation residual
    let v := variance observation μ
    let e := variance residual μ
    let ρ := covariance simulation observation μ /
      (Real.sqrt (variance simulation μ) * Real.sqrt v)
    generalizedNse gain bias v e =
        1 - (∫ ω, (simulation ω / gain - observation ω)^2 ∂μ) / v ∧
      generalizedNse gain bias v e ≤ 2 - 1 / ρ^2 ∧
      1 / (1 + randomNoiseRatio gain v e) = ρ^2 := by
  have hupper := upper_efficiencies_eq_correlation observation residual gain bias hgain
    hobs herr hvariance huncorrelated
  exact ⟨generalized_nse_eq_rescaled_series observation residual gain bias hgain
    hobs herr hmean huncorrelated,
    (generalized_nse_upper_bound gain bias (variance observation μ) (variance residual μ)
      hgain hvariance).trans_eq hupper.1, hupper.2⟩

/-- At the paper's unit-noise boundary, the zero-bias KGE curve is
strictly below one half. The rounded description in Section 2.3 is
consistent with the exact formula, but the literal inequality is false. -/
theorem upper_kge_at_unit_noise_lt_half :
    let ρ := 1 / Real.sqrt 2
    2 - 1 / ρ^2 = 0 ∧
      ForecastEfficiency.kgeComponents ρ (1 / ρ) 1 < 1 / 2 := by
  let s := Real.sqrt 2
  have hpos : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsq : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hupper : s < 17 / 12 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hinv : 1 / s = s / 2 := by
    apply (div_eq_iff hpos.ne').2
    nlinarith [hsq]
  have hhalfsq : (1 / s)^2 = 1 / 2 := by rw [div_pow, hsq]; norm_num
  have hreflect : (1 / s - 1)^2 + (s - 1)^2 = 9 / 2 - 3 * s := by
    rw [hinv]
    nlinarith [hsq]
  have hthreshold : 1 / 2 < Real.sqrt ((1 / s - 1)^2 + (s - 1)^2) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [hreflect]
    linarith
  change 2 - 1 / (1 / s)^2 = 0 ∧
    ForecastEfficiency.kgeComponents (1 / s) (1 / (1 / s)) 1 < 1 / 2
  constructor
  · rw [hhalfsq]
    norm_num
  · rw [upper_kge_curve]
    simp only [one_div, inv_inv] at hthreshold ⊢
    linarith

#print axioms upper_kge_at_unit_noise_lt_half
#print axioms mixed_model_efficiency
#print axioms generalized_nse_upper_bound
#print axioms upper_kge_curve
#print axioms nse_eq_paper_equation_five
#print axioms additive_nse
#print axioms random_noise_ratio_affine_invariance
#print axioms generalized_nse_eq_rescaled_series
#print axioms upper_efficiencies_eq_correlation
#print axioms upper_nse_tendsto_atBot

end GeoLean.Hydrology.DucSawada2023Efficiency
