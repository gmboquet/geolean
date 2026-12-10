import GeoLean.Statistics.GammaExponentialMoment
import GeoLean.Statistics.ProductErrorLikelihood
import Mathlib.Probability.Distributions.Exponential

/-!
# Residual laws of independent prediction and observation draws

Independence within a pair is a premise about its joint law. It neither
assumes nor establishes independence of different residuals in a series.
-/

namespace GeoLean.Statistics.IndependentResidualLaws

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

/-- Independent Gaussian marginals give a Gaussian difference with the
difference of means and sum of variances. -/
theorem gaussian_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {obs pred : Ω → ℝ} {μobs μpred : ℝ} {vobs vpred : ℝ≥0}
    (hp : Measurable pred) (hind : IndepFun obs pred P)
    (hobs : P.map obs = gaussianReal μobs vobs) (hpred : P.map pred = gaussianReal μpred vpred) :
    P.map (fun w => obs w - pred w) = gaussianReal (μobs - μpred) (vobs + vpred) := by
  have hmeas : Measurable (fun x : ℝ => -x) := by fun_prop
  have hneg : P.map ((fun x : ℝ => -x) ∘ pred) = gaussianReal (-μpred) vpred := by
    rw [← Measure.map_map hmeas hp, hpred, gaussianReal_map_neg]
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (hind.comp measurable_id hmeas) (by simpa using hobs) hneg
  simpa only [Function.comp_apply, id_eq, Pi.add_apply, sub_eq_add_neg] using h

/-- The difference of independent positive-rate exponential draws. -/
def exponentialDifference (rateObs ratePred : ℝ) : Measure ℝ :=
  ((expMeasure rateObs).prod (expMeasure ratePred)).map (fun z => z.1 - z.2)

private theorem expTail_Ioi (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Ioi x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  letI := isProbabilityMeasure_expMeasure hr
  have h : (expMeasure r).real (Ioi x) = Real.exp (-(r * x)) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one,
      ← cdf_eq_real, cdf_expMeasure_eq hr, if_pos hx]
    ring
  rw [← h, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem expTail_Ici (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Ici x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  letI : NoAtoms (expMeasure r) := GammaLaw.law_noAtoms 1 r
  rw [← measure_congr Ioi_ae_eq_Ici, expTail_Ioi r x hr hx]

private theorem exp_ae_nonneg (r : ℝ) (hr : 0 < r) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  letI := isProbabilityMeasure_expMeasure hr
  have h := expTail_Ici r 0 hr le_rfl
  rw [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h
  exact (mem_ae_iff_prob_eq_one measurableSet_Ici).2 h

private theorem integrate_exp_shift (r s t : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-(r * (t + y)))) ∂expMeasure s).toReal =
      s / (r + s) * Real.exp (-(r * t)) := by
  have hrate : -r < s := by linarith
  have hi : Integrable (fun y => Real.exp (-r * y)) (expMeasure s) :=
    (GammaExponentialMoment.integrable_exp_iff 1 s (-r) one_pos hs).2 hrate
  have he (y : ℝ) : Real.exp (-(r * (t + y))) = Real.exp (-(r * t)) * Real.exp (-r * y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh : Integrable (fun y => Real.exp (-(r * (t + y)))) (expMeasure s) := by
    simp_rw [he]
    exact hi.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ (fun _ => (Real.exp_pos _).le)),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => (Real.exp_pos _).le))]
  simp_rw [he]
  rw [integral_const_mul, show expMeasure s = GammaLaw.law 1 s from rfl,
    GammaExponentialMoment.integral_exp 1 s (-r) one_pos hs hrate, GammaExponentialMoment.factor,
    Real.rpow_one, sub_neg_eq_add, add_comm s r, mul_comm]

theorem exponential_difference_upper (r s t : ℝ) (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t) :
    (exponentialDifference r s).real (Ioi t) = s / (r + s) * Real.exp (-(r * t)) := by
  letI := isProbabilityMeasure_expMeasure hr
  letI := isProbabilityMeasure_expMeasure hs
  have hmeas : Measurable (fun z : ℝ × ℝ => z.1 - z.2) := by fun_prop
  rw [exponentialDifference, Measure.real, Measure.map_apply hmeas measurableSet_Ioi,
    Measure.prod_apply_symm (hmeas measurableSet_Ioi)]
  have hsection (y : ℝ) : (fun x : ℝ => (x, y)) ⁻¹' ((fun z : ℝ × ℝ => z.1 - z.2) ⁻¹' Ioi t) = Ioi (t + y) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  simp_rw [hsection]
  rw [lintegral_congr_ae (f := fun y => expMeasure r (Ioi (t + y)))
    (g := fun y => ENNReal.ofReal (Real.exp (-(r * (t + y)))))
    ((exp_ae_nonneg s hs).mono (fun y hy => expTail_Ioi r (t + y) hr (add_nonneg ht hy)))]
  exact integrate_exp_shift r s t hr hs

theorem exponential_difference_lower (r s t : ℝ) (hr : 0 < r) (hs : 0 < s) (ht : t ≤ 0) :
    (exponentialDifference r s).real (Iic t) = r / (r + s) * Real.exp (s * t) := by
  letI := isProbabilityMeasure_expMeasure hr
  letI := isProbabilityMeasure_expMeasure hs
  have hmeas : Measurable (fun z : ℝ × ℝ => z.1 - z.2) := by fun_prop
  rw [exponentialDifference, Measure.real, Measure.map_apply hmeas measurableSet_Iic,
    Measure.prod_apply (hmeas measurableSet_Iic)]
  have hsection (x : ℝ) : (fun y : ℝ => (x, y)) ⁻¹' ((fun z : ℝ × ℝ => z.1 - z.2) ⁻¹' Iic t) = Ici (-t + x) := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_Ici]
    constructor <;> intro h <;> linarith
  simp_rw [hsection]
  rw [lintegral_congr_ae (f := fun x => expMeasure s (Ici (-t + x)))
    (g := fun x => ENNReal.ofReal (Real.exp (-(s * (-t + x)))))
    ((exp_ae_nonneg r hr).mono (fun x hx => expTail_Ici s (-t + x) hs (add_nonneg (neg_nonneg.mpr ht) hx)))]
  rw [integrate_exp_shift s r (-t) hs hr, mul_neg, neg_neg, add_comm s r]

theorem exponential_difference_probability (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    IsProbabilityMeasure (exponentialDifference r s) := by
  letI := isProbabilityMeasure_expMeasure hr
  letI := isProbabilityMeasure_expMeasure hs
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem exponential_difference_of_independent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {obs pred : Ω → ℝ} {r s : ℝ}
    (ho : Measurable obs) (hp : Measurable pred) (hind : IndepFun obs pred P)
    (hobs : P.map obs = expMeasure r) (hpred : P.map pred = expMeasure s) :
    P.map (fun w => obs w - pred w) = exponentialDifference r s := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map ho.aemeasurable hp.aemeasurable).1 hind
  rw [hobs, hpred] at hprod
  unfold exponentialDifference
  rw [← hprod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- At a common rate the CDF is that of a centered Laplace law with
scale `1/r`. Keeping separate rates makes the two tail slopes explicit. -/
theorem iid_exponential_difference_cdf (r t : ℝ) (hr : 0 < r) :
    cdf (exponentialDifference r r) t =
      if t ≤ 0 then Real.exp (r * t) / 2 else 1 - Real.exp (-(r * t)) / 2 := by
  letI := exponential_difference_probability r r hr hr
  have hh : r / (r + r) = 1 / 2 := by field_simp; ring
  by_cases ht : t ≤ 0
  · rw [if_pos ht, cdf_eq_real, exponential_difference_lower r r t hr hr ht, hh]
    ring
  · have h := measureReal_add_measureReal_compl (μ := exponentialDifference r r)
      (measurableSet_Iic (a := t))
    rw [compl_Iic, exponential_difference_upper r r t hr hr (le_of_not_ge ht),
      measureReal_univ_eq_one, hh] at h
    rw [if_neg ht, cdf_eq_real]
    linarith

theorem iid_exponential_difference_cdf_deriv (r t : ℝ) (hr : 0 < r) (ht : t ≠ 0) :
    HasDerivAt (cdf (exponentialDifference r r) : ℝ → ℝ)
      (ProductErrorLikelihood.laplaceDensity (1 / r) t) t := by
  have hscale : 1 / (2 * (1 / r)) = r / 2 := by field_simp
  rw [ProductErrorLikelihood.laplaceDensity, hscale,
    show -|t| / (1 / r) = -(r * |t|) by simp [mul_comm]]
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [abs_of_neg ht, show -(r * -t) = r * t by ring]
    have hd := (((hasDerivAt_id t).const_mul r).exp.div_const 2)
    have hn : ∀ᶠ x in 𝓝 t, x < 0 := Iio_mem_nhds ht
    have he : (cdf (exponentialDifference r r) : ℝ → ℝ) =ᶠ[𝓝 t] (fun x => Real.exp (r * id x) / 2) :=
      hn.mono (fun x hx => by rw [iid_exponential_difference_cdf r x hr, if_pos hx.le]; rfl)
    convert hd.congr_of_eventuallyEq he using 1
    simp [id_eq]
    ring
  · rw [abs_of_pos ht]
    have hd := (((((hasDerivAt_id t).const_mul r).neg).exp).div_const 2).const_sub 1
    have hn : ∀ᶠ x in 𝓝 t, 0 < x := Ioi_mem_nhds ht
    have he : (cdf (exponentialDifference r r) : ℝ → ℝ) =ᶠ[𝓝 t]
        (fun x => 1 - Real.exp ((-fun y => r * id y) x) / 2) :=
      hn.mono (fun x hx => by rw [iid_exponential_difference_cdf r x hr, if_neg hx.not_ge]; rfl)
    convert hd.congr_of_eventuallyEq he using 1
    simp [id_eq]
    ring

/-- Half of the pairs share a standard normal draw and half use opposite
signs. Both marginals are standard normal, but the residual has an atom. -/
def gaussianSignCoupling : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun x => (x, x)) +
    (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun x => (x, -x))

theorem gaussian_sign_coupling_marginals :
    gaussianSignCoupling.map Prod.fst = gaussianReal 0 1 ∧
      gaussianSignCoupling.map Prod.snd = gaussianReal 0 1 := by
  constructor
  · rw [gaussianSignCoupling, Measure.map_add _ _ measurable_fst,
      Measure.map_smul, Measure.map_smul, Measure.map_map measurable_fst (by fun_prop),
      Measure.map_map measurable_fst (by fun_prop)]
    change (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map id +
      (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map id = _
    rw [Measure.map_id, ← add_smul, ENNReal.add_halves, one_smul]
  · rw [gaussianSignCoupling, Measure.map_add _ _ measurable_snd,
      Measure.map_smul, Measure.map_smul, Measure.map_map measurable_snd (by fun_prop),
      Measure.map_map measurable_snd (by fun_prop)]
    change (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map id +
      (1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun x => -x) = _
    rw [Measure.map_id, gaussianReal_map_neg, neg_zero, ← add_smul, ENNReal.add_halves, one_smul]

theorem gaussian_sign_coupling_residual_atom :
    gaussianSignCoupling.map (fun x => x.1 - x.2) {0} = 1 / 2 := by
  have hm : Measurable (fun x : ℝ × ℝ => x.1 - x.2) := by fun_prop
  rw [gaussianSignCoupling, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    Measure.map_map hm (by fun_prop), Measure.map_map hm (by fun_prop)]
  change (((1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun x : ℝ => x - x)) +
    ((1 / 2 : ℝ≥0∞) • (gaussianReal 0 1).map (fun x : ℝ => x - -x))) {0} = _
  have hc : (fun x : ℝ => x - x) = fun _ => 0 := by simp
  have h₂ : (fun x : ℝ => x - -x) = fun x => 2 * x := by ext x; ring
  rw [hc, h₂, Measure.map_const, gaussianReal_map_const_mul, measure_univ, one_smul, mul_zero, mul_one]
  have hv : (⟨(2 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro hz
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) hz
    norm_num at h
  letI := noAtoms_gaussianReal (μ := 0) hv
  have hdirac : Measure.dirac (0 : ℝ) {0} = 1 := Measure.dirac_apply_of_mem (by simp)
  have hno : gaussianReal 0 ⟨(2 : ℝ) ^ 2, sq_nonneg _⟩ {0} = 0 := measure_singleton _
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hdirac, hno]
  simp

theorem gaussian_sign_coupling_residual_not_gaussian (m : ℝ) (v : ℝ≥0) :
    gaussianSignCoupling.map (fun x => x.1 - x.2) ≠ gaussianReal m v := by
  intro he
  have h := gaussian_sign_coupling_residual_atom
  rw [he] at h
  have hpos := ENNReal.half_pos (a := 1) one_ne_zero
  have hne : (1 / 2 : ℝ≥0∞) ≠ 1 := by
    intro heq
    have hadd := ENNReal.add_halves (1 : ℝ≥0∞)
    rw [heq] at hadd
    norm_num at hadd
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var] at h
    by_cases hm : m = 0
    · rw [Measure.dirac_apply_of_mem (by simp [hm])] at h
      exact hne h.symm
    · rw [show Measure.dirac m {0} = 0 by simp [hm]] at h
      exact hpos.ne' h.symm
  · letI := noAtoms_gaussianReal (μ := m) hv
    rw [measure_singleton] at h
    exact hpos.ne' h.symm

end

end GeoLean.Statistics.IndependentResidualLaws
