import GeoLean.Statistics.GeneralizedExtremeValueLaw
import GeoLean.Statistics.RealLawQuantile
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# GEV quantiles and return levels

A return period greater than one fixes an interior probability of
nonexceedance. The generalized inverse of the GEV law at that
probability is its exponential quantile coordinate. The calculation
uses the conventional GEV shape parameter, with positive shape for
the heavy upper tail.
-/

namespace GeoLean.Statistics.GEVReturnLevel

open MeasureTheory Set Filter
open GeneralizedExtremeValueLaw (coordinate law)
open RealLawQuantile (quantile quantile_le_iff)
open scoped Topology

noncomputable section

theorem probability_cdf_at_coordinate (μ σ ξ : ℝ) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    ProbabilityTheory.cdf (law μ σ ξ) (coordinate μ σ ξ t) = Real.exp (-t) := by
  rw [ProbabilityTheory.cdf_eq_real]
  exact GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ ξ hσ ht

theorem quantile_at_coordinate (μ σ ξ : ℝ) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    quantile (law μ σ ξ) (Real.exp (-t)) = coordinate μ σ ξ t := by
  let F := law μ σ ξ
  let p := Real.exp (-t)
  let q := quantile F p
  have hp₀ : 0 < p := Real.exp_pos _
  have hp₁ : p < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.mpr ht)
  have hc := probability_cdf_at_coordinate μ σ ξ hσ ht
  apply le_antisymm ((quantile_le_iff F p hp₀ hp₁ _).2 hc.ge)
  by_contra! hq
  have hcont : ContinuousAt (coordinate μ σ ξ) t :=
    (GeneralizedExtremeValueLaw.coordinate_hasDerivAt μ σ ξ ht).continuousAt
  have hn : (coordinate μ σ ξ) ⁻¹' Ioi q ∈ 𝓝 t :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds hq)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let s := t + δ / 2
  have hts : t < s := by dsimp [s]; linarith
  have hs : s ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hts.le)]
    dsimp [s]
    linarith
  have hqs : q ≤ coordinate μ σ ξ s := (show q < coordinate μ σ ξ s from hball hs).le
  have hp := (quantile_le_iff F p hp₀ hp₁ _).1 hqs
  rw [probability_cdf_at_coordinate μ σ ξ hσ (ht.trans hts)] at hp
  exact (not_le_of_gt (Real.exp_lt_exp.mpr (neg_lt_neg hts))) hp

theorem quantile_eq_coordinate (μ σ ξ p : ℝ) (hσ : 0 < σ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    quantile (law μ σ ξ) p = coordinate μ σ ξ (-Real.log p) := by
  have ht : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp₀ hp₁)
  have h := quantile_at_coordinate μ σ ξ hσ ht
  simpa only [neg_neg, Real.exp_log hp₀] using h

def nonexceedance (period : ℝ) : ℝ := 1 - period⁻¹

theorem nonexceedance_mem {period : ℝ} (h : 1 < period) : nonexceedance period ∈ Ioo (0 : ℝ) 1 := by
  have hay : 0 < period := zero_lt_one.trans h
  have hlt : period⁻¹ < 1 := by
    rw [inv_eq_one_div, div_lt_one hay]
    exact h
  exact ⟨sub_pos.mpr hlt, sub_lt_self _ (inv_pos.mpr hay)⟩

def returnLevel (μ σ ξ period : ℝ) : ℝ :=
  quantile (law μ σ ξ) (nonexceedance period)

theorem returnLevel_eq_coordinate (μ σ ξ period : ℝ) (hσ : 0 < σ) (h : 1 < period) :
    returnLevel μ σ ξ period = coordinate μ σ ξ (-Real.log (nonexceedance period)) :=
  quantile_eq_coordinate μ σ ξ _ hσ (nonexceedance_mem h).1 (nonexceedance_mem h).2

theorem returnLevel_cdf (μ σ ξ period : ℝ) (hσ : 0 < σ) (h : 1 < period) :
    ProbabilityTheory.cdf (law μ σ ξ) (returnLevel μ σ ξ period) = 1 - period⁻¹ := by
  have hp := nonexceedance_mem h
  have ht : 0 < -Real.log (nonexceedance period) := neg_pos.mpr (Real.log_neg hp.1 hp.2)
  rw [returnLevel_eq_coordinate μ σ ξ period hσ h, probability_cdf_at_coordinate μ σ ξ hσ ht,
    neg_neg, Real.exp_log hp.1]
  rfl

theorem exceedance_at_returnLevel (μ σ ξ period : ℝ) (hσ : 0 < σ) (h : 1 < period) :
    (law μ σ ξ).real (Ioi (returnLevel μ σ ξ period)) = period⁻¹ := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one,
    ← ProbabilityTheory.cdf_eq_real, returnLevel_cdf μ σ ξ period hσ h]
  ring

theorem strictMonoOn_returnLevel (μ σ ξ : ℝ) (hσ : 0 < σ) :
    StrictMonoOn (returnLevel μ σ ξ) (Ioi 1) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have hT₁' : 1 < T₁ := hT₁
  have hT₂' : 1 < T₂ := hT₂
  have hp₁ := nonexceedance_mem hT₁'
  have hp₂ := nonexceedance_mem hT₂'
  have hinv : T₂⁻¹ < T₁⁻¹ := (inv_lt_inv₀ (zero_lt_one.trans hT₂') (zero_lt_one.trans hT₁')).2 hlt
  have hp : nonexceedance T₁ < nonexceedance T₂ := sub_lt_sub_left hinv 1
  rw [returnLevel_eq_coordinate μ σ ξ _ hσ hT₁', returnLevel_eq_coordinate μ σ ξ _ hσ hT₂']
  exact (GeneralizedExtremeValueLaw.coordinate_strictAntiOn μ σ ξ hσ)
    (neg_pos.mpr (Real.log_neg hp₂.1 hp₂.2)) (neg_pos.mpr (Real.log_neg hp₁.1 hp₁.2))
    (neg_lt_neg (Real.log_lt_log hp₁.1 hp))

theorem coordinate_affine (μ σ ξ t : ℝ) : coordinate μ σ ξ t = μ + σ * coordinate 0 1 ξ t := by
  by_cases h : ξ = 0
  · simp [coordinate, h]
  · simp [coordinate, h]; ring

theorem tendsto_coordinate_shape_zero (μ σ t : ℝ) :
    Tendsto (fun ξ => coordinate μ σ ξ t) (𝓝[≠] 0) (𝓝 (coordinate μ σ 0 t)) := by
  have hd : HasDerivAt (fun a : ℝ => Real.exp (-a * Real.log t)) (-Real.log t) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).neg).mul_const (Real.log t)).exp
    simpa using h
  have hs : Tendsto (fun a : ℝ => a⁻¹ * (Real.exp (-a * Real.log t) - 1))
      (𝓝[≠] 0) (𝓝 (-Real.log t)) := by
    simpa [smul_eq_mul] using hd.tendsto_slope_zero
  have he : (fun a => μ + σ * (a⁻¹ * (Real.exp (-a * Real.log t) - 1))) =ᶠ[𝓝[≠] 0]
      fun a => coordinate μ σ a t := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha₀ : a ≠ 0 := ha
    simp [coordinate, ha₀, div_eq_mul_inv, mul_assoc]
  have h := (tendsto_const_nhds.add (hs.const_mul σ)).congr' he
  convert h using 1
  simp [coordinate]

theorem returnLevel_abs_sub_le (μ₁ σ₁ μ₂ σ₂ ξ T : ℝ)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hT : 1 < T) :
    |returnLevel μ₁ σ₁ ξ T - returnLevel μ₂ σ₂ ξ T| ≤
      |μ₁ - μ₂| + |σ₁ - σ₂| * |coordinate 0 1 ξ (-Real.log (nonexceedance T))| := by
  let z := coordinate 0 1 ξ (-Real.log (nonexceedance T))
  rw [returnLevel_eq_coordinate μ₁ σ₁ ξ T hσ₁ hT, returnLevel_eq_coordinate μ₂ σ₂ ξ T hσ₂ hT,
    coordinate_affine μ₁ σ₁, coordinate_affine μ₂ σ₂]
  change |μ₁ + σ₁ * z - (μ₂ + σ₂ * z)| ≤ |μ₁ - μ₂| + |σ₁ - σ₂| * |z|
  rw [show μ₁ + σ₁ * z - (μ₂ + σ₂ * z) = (μ₁ - μ₂) + (σ₁ - σ₂) * z by ring, ← abs_mul]
  exact abs_add_le _ _

end

end GeoLean.Statistics.GEVReturnLevel
