import GeoLean.Statistics.GeneralizedParetoCRPS

/-!
# The generalized Pareto row of Zamo and Naveau (2018), Table 1

Friederichs and Thorarinsdottir (2012) give the generalized Pareto CDF
and its CRPS in Eqs. (8), (11), and (12). The shared derivation uses the
threshold-integral definition, so the positive-shape calculation does
not require a separate energy-score representation.
-/

namespace GeoLean.Statistics.ZamoNaveauGeneralizedParetoReference

open ContinuousRankedProbabilityScore (cdf score)
open GeneralizedParetoLaw (law coordinate rank)
open GeneralizedParetoCRPS (decaySegment)

noncomputable section

/-- Friederichs and Thorarinsdottir Eq. (11) on the interior of the support. -/
def nonzeroReference (u σ ξ y : ℝ) : ℝ :=
  let p := cdf (law u σ ξ) y
  (u - y - σ / ξ) * (1 - 2 * p) -
    2 * σ / (ξ * (ξ - 1)) * (1 / (ξ - 2) + (1 - p) * (1 + ξ * (y - u) / σ))

/-- Friederichs and Thorarinsdottir Eq. (12) for shape zero. -/
def exponentialReference (u σ y : ℝ) : ℝ :=
  y - u - σ * (2 * cdf (law u σ 0) y - 1 / 2)

theorem cdf_nonzero_shape (u σ ξ y : ℝ) (hσ : 0 < σ) (hξ : ξ ≠ 0) (hy : u ≤ y)
    (hp : 0 < 1 + ξ * (y - u) / σ) :
    cdf (law u σ ξ) y = 1 - (1 + ξ * (y - u) / σ) ^ (-1 / ξ) := by
  rw [GeneralizedParetoLaw.cdf_of_support u σ ξ y hσ hy hp, rank, if_neg hξ,
    Real.rpow_def_of_pos hp]
  congr 2
  ring

theorem cdf_exponential_shape (u σ y : ℝ) (hσ : 0 < σ) (hy : u ≤ y) :
    cdf (law u σ 0) y = 1 - Real.exp (-(y - u) / σ) := by
  rw [GeneralizedParetoLaw.cdf_of_support u σ 0 y hσ hy (by simp),
    rank, if_pos rfl, neg_div]

theorem table_one_generalized_pareto_reference (u σ ξ y : ℝ) (hσ : 0 < σ)
    (hξ : ξ < 2) (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) (hy : u ≤ y)
    (hp : 0 < 1 + ξ * (y - u) / σ) :
    score (law u σ ξ) y = nonzeroReference u σ ξ y := by
  let t := rank u σ ξ y
  have ht : 0 ≤ t := GeneralizedParetoLaw.rank_nonneg u σ ξ y hσ hy hp
  have ht' : coordinate u σ ξ t = y := GeneralizedParetoLaw.coordinate_rank u σ ξ y hσ hp
  have hb : 1 + ξ * (y - u) / σ = Real.exp (ξ * t) := by
    rw [← ht']
    exact GeneralizedParetoLaw.argument_at_coordinate u σ ξ t hσ
  have he : Real.exp (-(1 - ξ) * t) = (1 - cdf (law u σ ξ) y) * (1 + ξ * (y - u) / σ) := by
    rw [GeneralizedParetoLaw.cdf_of_support u σ ξ y hσ hy hp, sub_sub_cancel, hb,
      ← Real.exp_add]
    congr 1
    ring
  have hscore := GeneralizedParetoCRPS.score_at_coordinate u σ ξ hσ hξ ht
  rw [ht', decaySegment, if_neg (sub_ne_zero.mpr hξ1.symm), he] at hscore
  rw [hscore, nonzeroReference]
  have hξ2 : ξ ≠ 2 := ne_of_lt hξ
  have hsub1 : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  have hsub2 : 2 - ξ ≠ 0 := sub_ne_zero.mpr hξ2.symm
  have hrev1 : ξ - 1 ≠ 0 := sub_ne_zero.mpr hξ1
  have hrev2 : ξ - 2 ≠ 0 := sub_ne_zero.mpr hξ2
  field_simp [hσ.ne', hξ0, hsub1, hsub2, hrev1, hrev2]
  ring

theorem table_one_exponential_pareto_reference (u σ y : ℝ) (hσ : 0 < σ) (hy : u ≤ y) :
    score (law u σ 0) y = exponentialReference u σ y := by
  let t := rank u σ 0 y
  have ht : 0 ≤ t := GeneralizedParetoLaw.rank_nonneg u σ 0 y hσ hy (by simp)
  have ht' : coordinate u σ 0 t = y := GeneralizedParetoLaw.coordinate_rank u σ 0 y hσ (by simp)
  have hscore := GeneralizedParetoCRPS.score_at_coordinate u σ 0 hσ (by norm_num) ht
  rw [ht'] at hscore
  rw [exponentialReference, hscore, GeneralizedParetoLaw.cdf_of_support u σ 0 y hσ hy (by simp)]
  norm_num [decaySegment, t]
  ring

/-- The threshold score is finite at unit shape, where Eq. (11) is singular. -/
theorem unit_shape_reference (u σ y : ℝ) (hσ : 0 < σ) (hy : u ≤ y) :
    score (law u σ 1) y = y - u - 2 * σ * rank u σ 1 y + σ := by
  have hp : 0 < 1 + (1 : ℝ) * (y - u) / σ := by
    have h := div_nonneg (sub_nonneg.mpr hy) hσ.le
    simpa only [one_mul] using add_pos_of_pos_of_nonneg zero_lt_one h
  have ht := GeneralizedParetoLaw.rank_nonneg u σ 1 y hσ hy hp
  have h := GeneralizedParetoCRPS.score_at_coordinate u σ 1 hσ (by norm_num) ht
  rw [GeneralizedParetoLaw.coordinate_rank u σ 1 y hσ hp] at h
  norm_num [decaySegment] at h
  exact h

theorem negative_shape_endpoint_score (u σ ξ : ℝ) (hσ : 0 < σ) (hξ : ξ < 0) :
    score (law u σ ξ) (u - σ / ξ) =
      -(σ / ξ) - 2 * σ / (1 - ξ) + σ / (2 - ξ) := by
  have hy : u ≤ u - σ / ξ := by
    linarith only [div_nonpos_of_nonneg_of_nonpos hσ.le hξ.le]
  have he : 1 + ξ * (u - σ / ξ - u) / σ = 0 := by
    field_simp [hσ.ne', hξ.ne]
    ring
  have hp := he.le
  rw [GeneralizedParetoCRPS.score_above_support u σ ξ (u - σ / ξ) hσ hy hp]
  ring

end

end GeoLean.Statistics.ZamoNaveauGeneralizedParetoReference
