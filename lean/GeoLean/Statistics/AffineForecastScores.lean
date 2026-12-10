import GeoLean.Statistics.ForecastEfficiency

/-!
# Efficiency scores for affine transforms of one observed record

The observation and simulation are matched at each index. Affine transforms
cover the synthetic discharge offsets used to compare NSE and KGE. All
score-ratio denominators are bound explicitly where they are needed.
-/

namespace GeoLean.Statistics.AffineForecastScores

open GeoLean.Statistics.ForecastEfficiency
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

def affine (gain bias : ℝ) (observation : Index → ℝ) : Index → ℝ :=
  fun i => gain * observation i + bias

theorem mean_affine (observation : Index → ℝ) (gain bias : ℝ) :
    mean (affine gain bias observation) = gain * mean observation + bias := by
  simp only [mean, affine, Finset.expect_add_distrib, ← Finset.mul_expect,
    Fintype.expect_const]

theorem variance_affine (observation : Index → ℝ) (gain bias : ℝ) :
    variance (affine gain bias observation) = gain^2 * variance observation := by
  rw [variance, mean_affine, variance, Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro i _
  unfold affine
  ring

theorem covariance_affine (observation : Index → ℝ) (gain bias : ℝ) :
    covariance (affine gain bias observation) observation = gain * variance observation := by
  rw [covariance, mean_affine, variance, Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro i _
  unfold affine
  ring

theorem mse_affine (observation : Index → ℝ) (gain bias : ℝ) :
    mse (affine gain bias observation) observation =
      (gain - 1)^2 * variance observation + ((gain - 1) * mean observation + bias)^2 := by
  rw [mse_decomposition, variance_affine, covariance_affine, mean_affine]
  ring

/-- For a positive-gain forecast, Pearson correlation is one and the
standard-deviation ratio is the gain. The fractional offset affects
only the mean-ratio component. -/
theorem pairedKge_affine (observation : Index → ℝ) (gain bias : ℝ)
    (hgain : 0 < gain) (hvariance : 0 < variance observation) (hmean : mean observation ≠ 0) :
    pairedKge (affine gain bias observation) observation =
      some (kgeComponents 1 gain (gain + bias / mean observation)) := by
  let σ := standardDeviation observation
  have hσ : 0 < σ := Real.sqrt_pos.2 hvariance
  have hσsq : σ^2 = variance observation := Real.sq_sqrt hvariance.le
  have hσaffine : standardDeviation (affine gain bias observation) = gain * σ := by
    unfold standardDeviation
    rw [variance_affine, Real.sqrt_mul (sq_nonneg gain), Real.sqrt_sq hgain.le]
    rfl
  have ha : 0 < standardDeviation (affine gain bias observation) := by
    rw [hσaffine]
    exact mul_pos hgain hσ
  have hcorrelation : pearson (affine gain bias observation) observation = 1 := by
    rw [pearson, covariance_affine, hσaffine, ← hσsq]
    change gain * σ^2 / (gain * σ * σ) = 1
    field_simp [hgain.ne', hσ.ne']
  have hRatio : standardDeviation (affine gain bias observation) / standardDeviation observation =
      gain := by
    rw [hσaffine]
    exact mul_div_cancel_right₀ gain hσ.ne'
  have hmeanRatio : mean (affine gain bias observation) / mean observation =
      gain + bias / mean observation := by
    rw [mean_affine, add_div, mul_div_cancel_right₀ gain hmean]
  rw [pairedKge, if_pos ⟨ha, hσ, hmean⟩, hcorrelation, hRatio, hmeanRatio]

/-- The three scale factors in Mizukami et al. (2019), Eq. (1).
Each scale multiplies its component deviation before taking the norm. -/
noncomputable def scaledKge (correlationScale variabilityScale biasScale : ℝ)
    (correlation variability meanRatio : ℝ) : ℝ :=
  1 - Real.sqrt ((correlationScale * (correlation - 1))^2 +
    (variabilityScale * (variability - 1))^2 + (biasScale * (meanRatio - 1))^2)

/-- If only the mean component deviates from one, weights on the other
two components have zero contribution. -/
theorem scaledKge_of_mean_bias_only (correlationScale variabilityScale biasScale meanRatio : ℝ) :
    scaledKge correlationScale variabilityScale biasScale 1 1 meanRatio =
      1 - |biasScale * (meanRatio - 1)| := by
  simp [scaledKge, Real.sqrt_sq_eq_abs]

#print axioms scaledKge_of_mean_bias_only
#print axioms mean_affine
#print axioms variance_affine
#print axioms covariance_affine
#print axioms mse_affine
#print axioms pairedKge_affine

end GeoLean.Statistics.AffineForecastScores
