import GeoLean.Statistics.GammaLaw
import GeoLean.Statistics.ProbabilityWeightedCRPS
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Generalized extreme value laws in exponential coordinates

For `t > 0`, the quantile at probability `exp (-t)` is strictly decreasing
as a function of `t`.  Its expectation and truncated moments reduce to
Gamma integrals.  The nonzero-shape first-moment regime is `ξ < 1`.
-/

namespace GeoLean.Statistics.GeneralizedExtremeValueLaw

open MeasureTheory Set Filter
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

/-- Exponential quantile coordinate; for positive `t`, the CDF is `exp (-t)`. -/
def coordinate (μ σ ξ t : ℝ) : ℝ :=
  μ + if ξ = 0 then -σ * Real.log t
    else (σ / ξ) * (Real.exp (-ξ * Real.log t) - 1)

/-- Inverse exponential coordinate on the printed GEV support. -/
def rank (μ σ ξ y : ℝ) : ℝ :=
  if ξ = 0 then Real.exp (-(y - μ) / σ)
    else (1 + ξ * (y - μ) / σ) ^ (-1 / ξ)

def law (μ σ ξ : ℝ) : Measure ℝ := (expMeasure 1).map (coordinate μ σ ξ)

/-- The unnormalised lower incomplete Gamma function, for `0 < a`. -/
def lowerIncompleteGamma (a t : ℝ) : ℝ := Real.Gamma a * cdf (GammaLaw.law a 1) t

private theorem base_eq_rpow {ξ t : ℝ} (ht : 0 < t) :
    Real.exp (-ξ * Real.log t) = t ^ (-ξ) := by
  rw [Real.rpow_def_of_pos ht]
  congr 1
  ring

private theorem exp_probability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private theorem exp_noAtoms : NoAtoms (expMeasure 1) := GammaLaw.law_noAtoms 1 1

theorem exp_pos_ae : ∀ᵐ t ∂(expMeasure 1), 0 < t := by
  letI := exp_probability
  letI := exp_noAtoms
  have hnonpos : (expMeasure 1).real (Iic 0) = 0 := by
    rw [← ProbabilityTheory.cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
    simp
  have hneg : (expMeasure 1) (Iio 0) = 0 := by
    apply measure_mono_null (Iio_subset_Iic_self : Iio (0 : ℝ) ⊆ Iic 0)
    exact (measureReal_eq_zero_iff (by finiteness)).mp hnonpos
  have hnonneg : ∀ᵐ t ∂(expMeasure 1), 0 ≤ t := by
    rw [ae_iff]
    simpa only [not_le] using hneg
  filter_upwards [hnonneg, (ae_iff (p := fun t : ℝ => t ≠ 0)).mpr (by simp)] with t ht ht0
  exact lt_of_le_of_ne ht (Ne.symm ht0)

private theorem exp_real_Ioi {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ioi t) = Real.exp (-t) := by
  letI := exp_probability
  letI := exp_noAtoms
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one,
    ← ProbabilityTheory.cdf_eq_real, cdf_expMeasure_eq zero_lt_one, if_pos ht]
  ring

private theorem exp_real_Ici {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ici t) = Real.exp (-t) := by
  letI := exp_noAtoms
  have h := exp_real_Ioi ht
  rw [Measure.real, measure_congr (Ioi_ae_eq_Ici (μ := expMeasure 1))] at h
  exact h

private theorem preimage_Iic_at_coordinate (μ σ ξ : ℝ) (hσ : 0 < σ)
    {t : ℝ} (ht : 0 < t) (hanti : StrictAntiOn (coordinate μ σ ξ) (Ioi 0)) :
    (coordinate μ σ ξ) ⁻¹' Iic (coordinate μ σ ξ t) =ᵐ[expMeasure 1] Ici t := by
  filter_upwards [exp_pos_ae] with x hx
  exact propext (hanti.le_iff_ge hx ht)

private theorem preimage_Iio_at_coordinate (μ σ ξ : ℝ) (hσ : 0 < σ)
    {t : ℝ} (ht : 0 < t) (hanti : StrictAntiOn (coordinate μ σ ξ) (Ioi 0)) :
    (coordinate μ σ ξ) ⁻¹' Iio (coordinate μ σ ξ t) =ᵐ[expMeasure 1] Ioi t := by
  filter_upwards [exp_pos_ae] with x hx
  exact propext (hanti.lt_iff_gt hx ht)

theorem coordinate_hasDerivAt (μ σ ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (coordinate μ σ ξ)
      (-σ * Real.exp (-ξ * Real.log t) / t) t := by
  by_cases hξ : ξ = 0
  · subst ξ
    have hd := (((Real.hasDerivAt_log ht.ne').const_mul (-σ)).const_add μ)
    convert hd using 1
    funext x
    simp [coordinate]
    simp [div_eq_mul_inv]
  · have hd := (((((Real.hasDerivAt_log ht.ne').const_mul (-ξ)).exp).sub_const 1).const_mul
      (σ / ξ)).const_add μ
    unfold coordinate
    simp only [if_neg hξ]
    convert hd using 1
    field_simp [hξ, ht.ne']

theorem coordinate_measurable (μ σ ξ : ℝ) : Measurable (coordinate μ σ ξ) := by
  unfold coordinate
  split_ifs <;> fun_prop

theorem coordinate_strictAntiOn (μ σ ξ : ℝ) (hσ : 0 < σ) :
    StrictAntiOn (coordinate μ σ ξ) (Ioi 0) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
  · intro x hx
    exact (coordinate_hasDerivAt μ σ ξ hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (coordinate_hasDerivAt μ σ ξ hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hσ) (Real.exp_pos _)) hx

instance law_probability (μ σ ξ : ℝ) : IsProbabilityMeasure (law μ σ ξ) := by
  letI := exp_probability
  exact Measure.isProbabilityMeasure_map (coordinate_measurable μ σ ξ).aemeasurable

theorem cdf_at_coordinate (μ σ ξ : ℝ) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    cdf (law μ σ ξ) (coordinate μ σ ξ t) = Real.exp (-t) := by
  rw [cdf, Measure.real, law, Measure.map_apply (coordinate_measurable μ σ ξ) measurableSet_Iic,
    measure_congr (preimage_Iic_at_coordinate μ σ ξ hσ ht (coordinate_strictAntiOn μ σ ξ hσ)),
    ← Measure.real, exp_real_Ici ht.le]

theorem leftCdf_at_coordinate (μ σ ξ : ℝ) (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    ProbabilityWeightedCRPS.leftCdf (law μ σ ξ) (coordinate μ σ ξ t) = Real.exp (-t) := by
  rw [ProbabilityWeightedCRPS.leftCdf, Measure.real, law,
    Measure.map_apply (coordinate_measurable μ σ ξ) measurableSet_Iio,
    measure_congr (preimage_Iio_at_coordinate μ σ ξ hσ ht (coordinate_strictAntiOn μ σ ξ hσ)),
    ← Measure.real, exp_real_Ioi ht.le]

theorem rank_pos (μ σ ξ y : ℝ) (hξ : ξ ≠ 0)
    (hp : 0 < 1 + ξ * (y - μ) / σ) : 0 < rank μ σ ξ y := by
  simp only [rank, if_neg hξ]
  exact Real.rpow_pos_of_pos hp _

theorem coordinate_rank (μ σ ξ y : ℝ) (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hp : 0 < 1 + ξ * (y - μ) / σ) : coordinate μ σ ξ (rank μ σ ξ y) = y := by
  have hr : Real.log (rank μ σ ξ y) = (-1 / ξ) * Real.log (1 + ξ * (y - μ) / σ) := by
    rw [rank, if_neg hξ, Real.log_rpow hp]
  have he : Real.exp (-ξ * Real.log (rank μ σ ξ y)) = 1 + ξ * (y - μ) / σ := by
    rw [hr, show -ξ * ((-1 / ξ) * Real.log (1 + ξ * (y - μ) / σ)) =
      Real.log (1 + ξ * (y - μ) / σ) by field_simp [hξ], Real.exp_log hp]
  simp only [coordinate, if_neg hξ, he]
  field_simp [hσ.ne', hξ]
  ring

theorem cdf_nonzero_of_support (μ σ ξ y : ℝ) (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hp : 0 < 1 + ξ * (y - μ) / σ) :
    cdf (law μ σ ξ) y = Real.exp (-((1 + ξ * (y - μ) / σ) ^ (-1 / ξ))) := by
  calc
    cdf (law μ σ ξ) y = cdf (law μ σ ξ) (coordinate μ σ ξ (rank μ σ ξ y)) :=
      congrArg (cdf (law μ σ ξ)) (coordinate_rank μ σ ξ y hσ hξ hp).symm
    _ = Real.exp (-rank μ σ ξ y) :=
      cdf_at_coordinate μ σ ξ hσ (rank_pos μ σ ξ y hξ hp)
    _ = _ := by rw [rank, if_neg hξ]

theorem coordinate_rank_zero (μ σ y : ℝ) (hσ : 0 < σ) :
    coordinate μ σ 0 (rank μ σ 0 y) = y := by
  simp [coordinate, rank, Real.log_exp]
  field_simp [hσ.ne']
  ring

theorem cdf_zero_shape (μ σ y : ℝ) (hσ : 0 < σ) :
    cdf (law μ σ 0) y = Real.exp (-Real.exp (-(y - μ) / σ)) := by
  calc
    cdf (law μ σ 0) y = cdf (law μ σ 0) (coordinate μ σ 0 (rank μ σ 0 y)) :=
      congrArg (cdf (law μ σ 0)) (coordinate_rank_zero μ σ y hσ).symm
    _ = Real.exp (-rank μ σ 0 y) := cdf_at_coordinate μ σ 0 hσ (by
      simp only [rank, if_pos]
      exact Real.exp_pos _)
    _ = _ := by rw [rank, if_pos rfl]

private theorem density_unit_mul_rpow (a : ℝ) (ha : 0 < a) (x : ℝ) :
    GammaLaw.density 1 1 x * x ^ (a - 1) = Real.Gamma a * GammaLaw.density a 1 x := by
  by_cases hx : 0 ≤ x
  · simp only [GammaLaw.density, gammaPDFReal, if_pos hx, Real.Gamma_one, div_one,
      sub_self, Real.rpow_zero, mul_one, one_mul, Real.one_rpow]
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
  · simp [GammaLaw.density, gammaPDFReal, hx]

private theorem density_unit_mul_rpow_exp (a : ℝ) (ha : 0 < a) (x : ℝ) :
    GammaLaw.density 1 1 x * x ^ (a - 1) * Real.exp (-x) =
      (Real.Gamma a / (2 : ℝ) ^ a) * GammaLaw.density a 2 x := by
  by_cases hx : 0 ≤ x
  · simp only [GammaLaw.density, gammaPDFReal, if_pos hx, Real.Gamma_one, div_one,
      sub_self, Real.rpow_zero, mul_one, one_mul, Real.one_rpow]
    rw [show -(2 * x) = -x + -x by ring, Real.exp_add]
    field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos two_pos a).ne']
  · simp [GammaLaw.density, gammaPDFReal, hx]

theorem integrable_rpow_exp (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ (a - 1)) (expMeasure 1) := by
  apply (GammaLaw.integrable_iff_density 1 1 zero_lt_one zero_lt_one
    (fun x : ℝ => x ^ (a - 1))).mpr
  simp_rw [density_unit_mul_rpow a ha]
  exact (GammaLaw.density_integrable a 1 ha zero_lt_one).const_mul _

theorem integral_rpow_exp (a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, x ^ (a - 1) ∂expMeasure 1) = Real.Gamma a := by
  change (∫ x : ℝ, x ^ (a - 1) ∂GammaLaw.law 1 1) = _
  rw [GammaLaw.integral_density 1 1 zero_lt_one zero_lt_one]
  simp_rw [density_unit_mul_rpow a ha]
  rw [integral_const_mul, GammaLaw.integral_density_eq_one a 1 ha zero_lt_one, mul_one]

theorem integrable_rpow_exp_two (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ (a - 1) * Real.exp (-x)) (expMeasure 1) := by
  apply (GammaLaw.integrable_iff_density 1 1 zero_lt_one zero_lt_one
    (fun x : ℝ => x ^ (a - 1) * Real.exp (-x))).mpr
  simp_rw [← mul_assoc, density_unit_mul_rpow_exp a ha]
  exact (GammaLaw.density_integrable a 2 ha two_pos).const_mul _

theorem integral_rpow_exp_two (a : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, x ^ (a - 1) * Real.exp (-x) ∂expMeasure 1) =
      Real.Gamma a / (2 : ℝ) ^ a := by
  change (∫ x : ℝ, x ^ (a - 1) * Real.exp (-x) ∂GammaLaw.law 1 1) = _
  rw [GammaLaw.integral_density 1 1 zero_lt_one zero_lt_one]
  simp_rw [← mul_assoc, density_unit_mul_rpow_exp a ha]
  rw [integral_const_mul, GammaLaw.integral_density_eq_one a 2 ha two_pos, mul_one]

theorem lower_rpow_exp (a t : ℝ) (ha : 0 < a) :
    (∫ x in Iic t, x ^ (a - 1) ∂expMeasure 1) = lowerIncompleteGamma a t := by
  change (∫ x in Iic t, x ^ (a - 1) ∂GammaLaw.law 1 1) = _
  rw [GammaLaw.setIntegral_density 1 1 zero_lt_one zero_lt_one _ measurableSet_Iic]
  simp_rw [density_unit_mul_rpow a ha]
  rw [integral_const_mul]
  have h := GammaLaw.setIntegral_density a 1 ha zero_lt_one (fun _ => 1)
    (s := Iic t) measurableSet_Iic
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  rw [lowerIncompleteGamma, ← h]
  rfl

theorem upper_rpow_exp (a t : ℝ) (ha : 0 < a) :
    (∫ x in Ici t, x ^ (a - 1) ∂expMeasure 1) =
      Real.Gamma a - lowerIncompleteGamma a t := by
  letI := exp_noAtoms
  have hi := integrable_rpow_exp a ha
  have hsplit := integral_add_compl (s := Iic t) measurableSet_Iic hi
  rw [compl_Iic, lower_rpow_exp a t ha, integral_rpow_exp a ha] at hsplit
  have hc : (∫ x in Ici t, x ^ (a - 1) ∂expMeasure 1) =
      ∫ x in Ioi t, x ^ (a - 1) ∂expMeasure 1 :=
    setIntegral_congr_set (Ioi_ae_eq_Ici (μ := expMeasure 1)).symm
  rw [hc]
  linarith

private theorem coordinate_eq_moment_form_ae (μ σ ξ : ℝ) (hξ : ξ ≠ 0) :
    (fun t => coordinate μ σ ξ t) =ᵐ[expMeasure 1]
      (fun t => (μ - σ / ξ) + (σ / ξ) * t ^ ((1 - ξ) - 1)) := by
  filter_upwards [exp_pos_ae] with t ht
  simp only [coordinate, if_neg hξ, base_eq_rpow (ξ := ξ) ht]
  rw [show (1 - ξ) - 1 = -ξ by ring]
  ring

theorem integrable_id_nonzero (μ σ ξ : ℝ) (hξ : ξ ≠ 0) (hξ1 : ξ < 1) :
    Integrable id (law μ σ ξ) := by
  letI := exp_probability
  apply (integrable_map_measure continuous_id.aestronglyMeasurable
    (coordinate_measurable μ σ ξ).aemeasurable).mpr
  have ha : 0 < 1 - ξ := sub_pos.mpr hξ1
  have hi := ((integrable_const (μ - σ / ξ)).add
    ((integrable_rpow_exp (1 - ξ) ha).const_mul (σ / ξ)))
  exact hi.congr (coordinate_eq_moment_form_ae μ σ ξ hξ).symm

theorem first_moment_nonzero (μ σ ξ : ℝ) (hξ : ξ ≠ 0) (hξ1 : ξ < 1) :
    (∫ x : ℝ, x ∂law μ σ ξ) = μ - σ / ξ + (σ / ξ) * Real.Gamma (1 - ξ) := by
  letI := exp_probability
  have ha : 0 < 1 - ξ := sub_pos.mpr hξ1
  rw [law, integral_map (f := fun x : ℝ => x) (coordinate_measurable μ σ ξ).aemeasurable
    continuous_id.aestronglyMeasurable]
  rw [integral_congr_ae (coordinate_eq_moment_form_ae μ σ ξ hξ),
    integral_add (integrable_const _) ((integrable_rpow_exp (1 - ξ) ha).const_mul _),
    integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul,
    integral_rpow_exp (1 - ξ) ha]

theorem lower_first_moment_at_coordinate_nonzero (μ σ ξ : ℝ) (hσ : 0 < σ)
    (hξ : ξ ≠ 0) (hξ1 : ξ < 1) {t : ℝ} (ht : 0 < t) :
    (∫ x in Iic (coordinate μ σ ξ t), x ∂law μ σ ξ) =
      (μ - σ / ξ) * Real.exp (-t) + (σ / ξ) *
        (Real.Gamma (1 - ξ) - lowerIncompleteGamma (1 - ξ) t) := by
  letI := exp_probability
  have ha : 0 < 1 - ξ := sub_pos.mpr hξ1
  rw [← integral_indicator measurableSet_Iic, law,
    integral_map (f := (Iic (coordinate μ σ ξ t)).indicator (fun x : ℝ => x))
      (coordinate_measurable μ σ ξ).aemeasurable
      (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable]
  have he : (fun x => (Iic (coordinate μ σ ξ t)).indicator (fun x : ℝ => x)
      (coordinate μ σ ξ x)) =ᵐ[expMeasure 1]
      (Ici t).indicator (fun x => coordinate μ σ ξ x) := by
    filter_upwards [exp_pos_ae] with x hx
    have hcmp := (coordinate_strictAntiOn μ σ ξ hσ).le_iff_ge hx ht
    simp only [indicator, mem_Iic, mem_Ici, hcmp]
  rw [integral_congr_ae he, integral_indicator measurableSet_Ici]
  have hm := coordinate_eq_moment_form_ae μ σ ξ hξ
  have hm' : (fun x => coordinate μ σ ξ x) =ᵐ[(expMeasure 1).restrict (Ici t)]
      (fun x => (μ - σ / ξ) + (σ / ξ) * x ^ ((1 - ξ) - 1)) := ae_restrict_of_ae hm
  rw [integral_congr_ae hm',
    integral_add (integrable_const _)
      (((integrable_rpow_exp (1 - ξ) ha).const_mul _).integrableOn),
    integral_const, measureReal_restrict_apply_univ, exp_real_Ici ht.le,
    smul_eq_mul, integral_const_mul,
    upper_rpow_exp (1 - ξ) t ha]
  ring

end

end GeoLean.Statistics.GeneralizedExtremeValueLaw
