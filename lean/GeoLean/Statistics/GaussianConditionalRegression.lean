import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.WithDensity

/-!
# Conditional regression for a bivariate Gaussian law

The joint density is written with observation first and response second.
Positive standard deviations and a strictly positive covariance determinant
are part of the model. The conditional Gaussian is a regular conditional law.
-/

namespace GeoLean.Statistics.GaussianConditionalRegression

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal

noncomputable section

structure Parameters where
  observationMean : ℝ
  responseMean : ℝ
  observationStd : ℝ
  responseStd : ℝ
  correlation : ℝ
  observationStd_pos : 0 < observationStd
  responseStd_pos : 0 < responseStd
  determinant_pos : 0 < 1 - correlation ^ 2

namespace Parameters

def slope (p : Parameters) : ℝ := p.correlation * p.responseStd / p.observationStd

def intercept (p : Parameters) : ℝ := p.responseMean - p.slope * p.observationMean

def conditionalMean (p : Parameters) (observation : ℝ) : ℝ :=
  p.responseMean + p.slope * (observation - p.observationMean)

def observationVariance (p : Parameters) : ℝ≥0 := ⟨p.observationStd ^ 2, sq_nonneg _⟩

def conditionalVariance (p : Parameters) : ℝ≥0 :=
  ⟨(1 - p.correlation ^ 2) * p.responseStd ^ 2,
    mul_nonneg p.determinant_pos.le (sq_nonneg _)⟩

theorem observationVariance_ne_zero (p : Parameters) : p.observationVariance ≠ 0 := by
  intro h
  exact pow_ne_zero 2 p.observationStd_pos.ne' (congrArg NNReal.toReal h)

theorem conditionalVariance_ne_zero (p : Parameters) : p.conditionalVariance ≠ 0 := by
  intro h
  exact mul_ne_zero p.determinant_pos.ne' (pow_ne_zero 2 p.responseStd_pos.ne')
    (congrArg NNReal.toReal h)

theorem conditionalMean_affine (p : Parameters) (observation : ℝ) :
    p.conditionalMean observation = p.slope * observation + p.intercept := by
  unfold conditionalMean intercept
  ring

def jointPDF (p : Parameters) (observation response : ℝ) : ℝ :=
  let x := (observation - p.observationMean) / p.observationStd
  let y := (response - p.responseMean) / p.responseStd
  (Real.sqrt (2 * Real.pi * p.observationStd ^ 2) *
    Real.sqrt (2 * Real.pi * ((1 - p.correlation ^ 2) * p.responseStd ^ 2)))⁻¹ *
      Real.exp (-(x ^ 2 - 2 * p.correlation * x * y + y ^ 2) /
        (2 * (1 - p.correlation ^ 2)))

theorem jointPDF_eq_standard (p : Parameters) (observation response : ℝ) :
    let x := (observation - p.observationMean) / p.observationStd
    let y := (response - p.responseMean) / p.responseStd
    p.jointPDF observation response =
      (2 * Real.pi * p.observationStd * p.responseStd * Real.sqrt (1 - p.correlation ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 - 2 * p.correlation * x * y + y ^ 2) /
          (2 * (1 - p.correlation ^ 2))) := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * p.observationStd ^ 2) =
      Real.sqrt (2 * Real.pi) * p.observationStd := by
    rw [Real.sqrt_mul hπ, Real.sqrt_sq p.observationStd_pos.le]
  have hsqrt' : Real.sqrt (2 * Real.pi * ((1 - p.correlation ^ 2) * p.responseStd ^ 2)) =
      Real.sqrt (2 * Real.pi) * (Real.sqrt (1 - p.correlation ^ 2) * p.responseStd) := by
    rw [Real.sqrt_mul hπ, Real.sqrt_mul p.determinant_pos.le, Real.sqrt_sq p.responseStd_pos.le]
  have hnorm : (Real.sqrt (2 * Real.pi) * p.observationStd) *
      (Real.sqrt (2 * Real.pi) * (Real.sqrt (1 - p.correlation ^ 2) * p.responseStd)) =
        2 * Real.pi * p.observationStd * p.responseStd * Real.sqrt (1 - p.correlation ^ 2) := by
    calc
      _ = (Real.sqrt (2 * Real.pi)) ^ 2 *
          (p.observationStd * p.responseStd * Real.sqrt (1 - p.correlation ^ 2)) := by ring
      _ = _ := by rw [Real.sq_sqrt hπ]; ring
  simp only [jointPDF, hsqrt, hsqrt', hnorm]

/-- Completing the square factors the normalized joint density. -/
theorem jointPDF_factor (p : Parameters) (observation response : ℝ) :
    p.jointPDF observation response =
      gaussianPDFReal p.observationMean p.observationVariance observation *
      gaussianPDFReal (p.conditionalMean observation) p.conditionalVariance response := by
  let x := (observation - p.observationMean) / p.observationStd
  let y := (response - p.responseMean) / p.responseStd
  have exponent_eq : -(x ^ 2 - 2 * p.correlation * x * y + y ^ 2) /
      (2 * (1 - p.correlation ^ 2)) =
      -(observation - p.observationMean) ^ 2 / (2 * p.observationStd ^ 2) +
        -(response - p.conditionalMean observation) ^ 2 /
          (2 * ((1 - p.correlation ^ 2) * p.responseStd ^ 2)) := by
    unfold x y conditionalMean slope
    field_simp [p.observationStd_pos.ne', p.responseStd_pos.ne', p.determinant_pos.ne']
    ring
  simp only [jointPDF, gaussianPDFReal_def, observationVariance, conditionalVariance, NNReal.coe_mk]
  rw [exponent_eq, Real.exp_add, mul_inv_rev]
  ac_rfl

def jointMeasure (p : Parameters) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
    fun z => ENNReal.ofReal (p.jointPDF z.1 z.2)

def conditionalKernel (p : Parameters) : Kernel ℝ ℝ :=
  (Kernel.const ℝ (volume : Measure ℝ)).withDensity
    fun x y => gaussianPDF (p.conditionalMean x) p.conditionalVariance y

theorem measurable_conditionalPDF (p : Parameters) :
    Measurable (fun z : ℝ × ℝ => gaussianPDF (p.conditionalMean z.1) p.conditionalVariance z.2) := by
  unfold gaussianPDF gaussianPDFReal conditionalMean
  fun_prop

theorem conditionalKernel_apply (p : Parameters) (observation : ℝ) :
    p.conditionalKernel observation =
      gaussianReal (p.conditionalMean observation) p.conditionalVariance := by
  rw [conditionalKernel, Kernel.withDensity_apply]
  · rw [Kernel.const_apply, gaussianReal_of_var_ne_zero _ p.conditionalVariance_ne_zero]
  · exact p.measurable_conditionalPDF

instance (p : Parameters) : IsMarkovKernel p.conditionalKernel :=
  ⟨fun x => by rw [p.conditionalKernel_apply]; infer_instance⟩

/-- The Gaussian conditional kernel disintegrates the law defined by the
bivariate density. Its first marginal is the observation's Gaussian law. -/
theorem jointMeasure_eq_compProd (p : Parameters) :
    p.jointMeasure = gaussianReal p.observationMean p.observationVariance ⊗ₘ
      p.conditionalKernel := by
  ext s hs
  have density_factor (x y : ℝ) : ENNReal.ofReal (p.jointPDF x y) =
      gaussianPDF p.observationMean p.observationVariance x *
      gaussianPDF (p.conditionalMean x) p.conditionalVariance y := by
    rw [p.jointPDF_factor, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rfl
  rw [jointMeasure, withDensity_apply _ hs,
    Measure.compProd_apply hs, gaussianReal_of_var_ne_zero _ p.observationVariance_ne_zero]
  simp_rw [p.conditionalKernel_apply,
    gaussianReal_apply _ p.conditionalVariance_ne_zero, density_factor]
  rw [← lintegral_indicator hs, lintegral_prod]
  · rw [lintegral_withDensity_eq_lintegral_mul₀]
    · refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply]
      rw [← lintegral_const_mul _, ← lintegral_indicator (measurable_prodMk_left hs)]
      · exact lintegral_congr fun y => by
          by_cases h : (x, y) ∈ s <;> simp [Set.indicator, h]
      · exact measurable_gaussianPDF _ _
    · exact (measurable_gaussianPDF _ _).aemeasurable
    · apply Measurable.aemeasurable
      simp_rw [← lintegral_indicator (measurable_prodMk_left hs)]
      exact (p.measurable_conditionalPDF.indicator hs).lintegral_prod_right'
  · exact ((measurable_gaussianPDF _ _).comp measurable_fst |>.mul
      p.measurable_conditionalPDF).indicator hs |>.aemeasurable

theorem jointMeasure_fst (p : Parameters) :
    p.jointMeasure.fst = gaussianReal p.observationMean p.observationVariance := by
  rw [p.jointMeasure_eq_compProd, Measure.fst_compProd]

instance (p : Parameters) : IsProbabilityMeasure p.jointMeasure := by
  rw [p.jointMeasure_eq_compProd]
  infer_instance

/-- The conditional law is defined almost everywhere with respect to the
observation marginal. The explicit Gaussian kernel gives a version at every observation. -/
theorem condDistrib_eq_gaussianReal (p : Parameters) :
    ∀ᵐ x ∂p.jointMeasure.fst,
      condDistrib Prod.snd Prod.fst p.jointMeasure x =
        gaussianReal (p.conditionalMean x) p.conditionalVariance := by
  have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := p.jointMeasure) measurable_fst measurable_snd (κ := p.conditionalKernel) (by
      change p.jointMeasure.map (fun z => (z.1, z.2)) = p.jointMeasure.fst ⊗ₘ p.conditionalKernel
      rw [show (fun z : ℝ × ℝ => (z.1, z.2)) = id from rfl, Measure.map_id,
        p.jointMeasure_fst, p.jointMeasure_eq_compProd])
  filter_upwards [h] with x hx
  rw [hx, p.conditionalKernel_apply]

theorem conditional_integral_eq_affine (p : Parameters) :
    ∀ᵐ x ∂p.jointMeasure.fst,
      (∫ y, y ∂condDistrib Prod.snd Prod.fst p.jointMeasure x) =
        p.slope * x + p.intercept := by
  filter_upwards [p.condDistrib_eq_gaussianReal] with x hx
  rw [hx, integral_id_gaussianReal, p.conditionalMean_affine]

def residual (p : Parameters) (sample : ℝ × ℝ) : ℝ :=
  sample.2 - p.conditionalMean sample.1

theorem measurable_residual (p : Parameters) : Measurable p.residual := by
  unfold residual conditionalMean
  fun_prop

/-- Subtracting the conditional mean leaves an independent centered Gaussian.
The equality is on the joint law of the observation and residual. -/
theorem observation_residual_joint (p : Parameters) :
    p.jointMeasure.map (fun z => (z.1, p.residual z)) =
      (gaussianReal p.observationMean p.observationVariance).prod
        (gaussianReal 0 p.conditionalVariance) := by
  have hm : Measurable (fun z : ℝ × ℝ => (z.1, p.residual z)) :=
    measurable_fst.prodMk p.measurable_residual
  ext s hs
  rw [Measure.map_apply hm hs, p.jointMeasure_eq_compProd, Measure.compProd_apply (hm hs),
    ← Measure.compProd_const, Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  have hm' : Measurable (fun y : ℝ => y - p.conditionalMean x) := by fun_prop
  have shifted : (gaussianReal (p.conditionalMean x) p.conditionalVariance).map
      (fun y => y - p.conditionalMean x) = gaussianReal 0 p.conditionalVariance := by
    rw [gaussianReal_map_sub_const, sub_self]
  rw [p.conditionalKernel_apply, Kernel.const_apply, ← shifted,
    Measure.map_apply hm' (measurable_prodMk_left hs)]
  rfl

theorem residual_law (p : Parameters) :
    p.jointMeasure.map p.residual = gaussianReal 0 p.conditionalVariance := by
  calc
    _ = (p.jointMeasure.map (fun z => (z.1, p.residual z))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (measurable_fst.prodMk p.measurable_residual)]
      rfl
    _ = _ := by rw [p.observation_residual_joint, Measure.map_snd_prod]; simp

theorem observation_indep_residual (p : Parameters) :
    IndepFun Prod.fst p.residual p.jointMeasure := by
  apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    p.measurable_residual.aemeasurable).2
  change _ = p.jointMeasure.fst.prod _
  rw [p.jointMeasure_fst, p.residual_law, p.observation_residual_joint]

end Parameters

end

end GeoLean.Statistics.GaussianConditionalRegression
