import GeoLean.Statistics.ContinuousRankedProbabilityScore
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Generalized Pareto laws from exponential coordinates

A unit exponential coordinate gives the quantiles of every generalized
Pareto shape. The coordinate map is strictly increasing at positive
scale. For negative shape its image has a finite upper endpoint.
-/

namespace GeoLean.Statistics.GeneralizedParetoLaw

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

def coordinate (u σ ξ t : ℝ) : ℝ :=
  u + if ξ = 0 then σ * t else (σ / ξ) * (Real.exp (ξ * t) - 1)

def rank (u σ ξ y : ℝ) : ℝ :=
  if ξ = 0 then (y - u) / σ else Real.log (1 + ξ * (y - u) / σ) / ξ

def law (u σ ξ : ℝ) : Measure ℝ := (expMeasure 1).map (coordinate u σ ξ)

@[simp] theorem coordinate_zero (u σ ξ : ℝ) : coordinate u σ ξ 0 = u := by
  by_cases h : ξ = 0 <;> simp [coordinate, h]

theorem coordinate_hasDerivAt (u σ ξ t : ℝ) :
    HasDerivAt (coordinate u σ ξ) (σ * Real.exp (ξ * t)) t := by
  by_cases h : ξ = 0
  · have hf : coordinate u σ ξ = fun x : ℝ => u + σ * x := by
      funext x
      simp [coordinate, h]
    rw [hf, h, zero_mul, Real.exp_zero, mul_one]
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul σ).const_add u
  · have hd := (((((hasDerivAt_id t).const_mul ξ).exp).sub_const 1).const_mul (σ / ξ)).const_add u
    convert hd using 1
    · funext x
      simp [coordinate, h]
    · simp only [id_eq, mul_one]
      field_simp

theorem coordinate_measurable (u σ ξ : ℝ) : Measurable (coordinate u σ ξ) :=
  (show Differentiable ℝ (coordinate u σ ξ) from fun t =>
    (coordinate_hasDerivAt u σ ξ t).differentiableAt).continuous.measurable

theorem coordinate_strictMono (u σ ξ : ℝ) (hσ : 0 < σ) : StrictMono (coordinate u σ ξ) :=
  strictMono_of_hasDerivAt_pos (coordinate_hasDerivAt u σ ξ)
    (fun _ => mul_pos hσ (Real.exp_pos _))

instance law_probability (u σ ξ : ℝ) : IsProbabilityMeasure (law u σ ξ) := by
  letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  exact Measure.isProbabilityMeasure_map (coordinate_measurable u σ ξ).aemeasurable

theorem cdf_at_coordinate (u σ ξ t : ℝ) (hσ : 0 < σ) :
    cdf (law u σ ξ) (coordinate u σ ξ t) = if 0 ≤ t then 1 - Real.exp (-t) else 0 := by
  have hpre : (coordinate u σ ξ) ⁻¹' Iic (coordinate u σ ξ t) = Iic t := by
    ext x
    exact (coordinate_strictMono u σ ξ hσ).le_iff_le
  letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [cdf, Measure.real, law, Measure.map_apply (coordinate_measurable u σ ξ) measurableSet_Iic,
    hpre]
  change cdf (expMeasure 1) t = _
  rw [cdf, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, one_mul]

theorem cdf_of_le_threshold (u σ ξ y : ℝ) (hσ : 0 < σ) (hy : y ≤ u) :
    cdf (law u σ ξ) y = 0 := by
  have h := cdf_at_coordinate u σ ξ 0 hσ
  simp at h
  exact le_antisymm ((measureReal_mono (Iic_subset_Iic.mpr hy)).trans_eq h) measureReal_nonneg

theorem argument_at_coordinate (u σ ξ t : ℝ) (hσ : 0 < σ) :
    1 + ξ * (coordinate u σ ξ t - u) / σ = Real.exp (ξ * t) := by
  by_cases h : ξ = 0
  · simp [h]
  · rw [coordinate, if_neg h]
    field_simp
    ring

theorem coordinate_rank (u σ ξ y : ℝ) (hσ : 0 < σ) (hy : 0 < 1 + ξ * (y - u) / σ) :
    coordinate u σ ξ (rank u σ ξ y) = y := by
  by_cases h : ξ = 0
  · simp only [coordinate, rank, if_pos h]
    field_simp
    ring
  · simp only [coordinate, rank, if_neg h]
    rw [mul_div_cancel₀ _ h, Real.exp_log hy]
    field_simp
    ring

theorem rank_nonneg (u σ ξ y : ℝ) (hσ : 0 < σ) (hy : u ≤ y)
    (hp : 0 < 1 + ξ * (y - u) / σ) : 0 ≤ rank u σ ξ y := by
  apply (coordinate_strictMono u σ ξ hσ).le_iff_le.mp
  rwa [coordinate_zero, coordinate_rank u σ ξ y hσ hp]

theorem cdf_of_support (u σ ξ y : ℝ) (hσ : 0 < σ) (hy : u ≤ y)
    (hp : 0 < 1 + ξ * (y - u) / σ) :
    cdf (law u σ ξ) y = 1 - Real.exp (-rank u σ ξ y) := by
  have h := cdf_at_coordinate u σ ξ (rank u σ ξ y) hσ
  rwa [coordinate_rank u σ ξ y hσ hp, if_pos (rank_nonneg u σ ξ y hσ hy hp)] at h

theorem cdf_of_above_support (u σ ξ y : ℝ) (hσ : 0 < σ) (hy : u ≤ y)
    (hp : 1 + ξ * (y - u) / σ ≤ 0) : cdf (law u σ ξ) y = 1 := by
  have hξ : ξ < 0 := by
    contrapose! hp
    have : 0 ≤ ξ * (y - u) / σ := div_nonneg (mul_nonneg hp (sub_nonneg.mpr hy)) hσ.le
    linarith
  have hpre : coordinate u σ ξ ⁻¹' Iic y = univ := by
    apply eq_univ_of_forall
    intro t
    change coordinate u σ ξ t ≤ y
    by_contra! ht
    have hi := div_lt_div_of_pos_right
      (mul_lt_mul_of_neg_left (sub_lt_sub_right ht u) hξ) hσ
    have h := (argument_at_coordinate u σ ξ t hσ).symm ▸ Real.exp_pos (ξ * t)
    linarith
  letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [cdf, Measure.real, law, Measure.map_apply (coordinate_measurable u σ ξ) measurableSet_Iic, hpre,
    measure_univ, ENNReal.toReal_one]

theorem support_image (u σ ξ : ℝ) (hσ : 0 < σ) :
    coordinate u σ ξ '' Ioi 0 = {y | u < y ∧ 0 < 1 + ξ * (y - u) / σ} := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [coordinate_zero] using coordinate_strictMono u σ ξ hσ ht
    · rw [argument_at_coordinate u σ ξ t hσ]
      exact Real.exp_pos _
  · rintro ⟨hy, hp⟩
    refine ⟨rank u σ ξ y, ?_, coordinate_rank u σ ξ y hσ hp⟩
    change 0 < rank u σ ξ y
    apply (coordinate_strictMono u σ ξ hσ).lt_iff_lt.mp
    rwa [coordinate_zero, coordinate_rank u σ ξ y hσ hp]

theorem coordinate_image_Ioc (u σ ξ t : ℝ) (hσ : 0 < σ) :
    coordinate u σ ξ '' Ioc 0 t = Ioc u (coordinate u σ ξ t) := by
  let hg := coordinate_strictMono u σ ξ hσ
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa only [coordinate_zero] using hg hx.1, hg.monotone hx.2⟩
  · intro hy
    have hp : 0 < 1 + ξ * (y - u) / σ := by
      by_cases hξ : 0 ≤ ξ
      · have hh := div_nonneg (mul_nonneg hξ (sub_nonneg.mpr hy.1.le)) hσ.le
        linarith
      · have hh := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left (sub_le_sub_right hy.2 u) (le_of_not_ge hξ)) hσ.le
        have h := (argument_at_coordinate u σ ξ t hσ).symm ▸ Real.exp_pos (ξ * t)
        linarith
    have hgy := coordinate_rank u σ ξ y hσ hp
    refine ⟨rank u σ ξ y, ⟨?_, ?_⟩, hgy⟩
    · apply hg.lt_iff_lt.mp
      rw [coordinate_zero, hgy]
      exact hy.1
    · apply hg.le_iff_le.mp
      rw [hgy]
      exact hy.2

end

end GeoLean.Statistics.GeneralizedParetoLaw
