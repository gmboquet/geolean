import GeoLean.Statistics.ScalarCRPSSurvival
import GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticDilog
import GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-!
# Bounded CRPS result for Taillardat et al. Appendix B(k)

The nonnegative square-root point-mass logistic law has an integrable squared
survival tail by comparison with `exp (-a - b * sqrt x)`. Consequently its
CRPS has an exact finite observation-dependent part and one remaining upper
tail constant. The finite part is evaluated by the dilogarithm primitive.

The literal printed expression is not forced into a closed-form theorem. On
the contrary, it is negative at `a = 0`, `b = 1`, `y = 0`, whereas every CRPS
threshold integral is nonnegative. Evaluation of the remaining tail constant
requires the separate Basel/tail-limit step and is deliberately left open.
-/

namespace GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticCRPS

open MeasureTheory Set Filter
open ContinuousRankedProbabilityScore (cdf score)
open scoped Topology

noncomputable section

open Taillardat2016SquareRootPointMassLogisticDilog

/-- Survival function of the Appendix B(k) response law. -/
def responseSurvival (a b x : ℝ) : ℝ :=
  ScalarCRPSSurvival.survival (Taillardat2016SquareRootPointMassLogisticLaw.law a b) x

/-- The unevaluated, integrable upper-tail contribution to the score. -/
def tailConstant (a b : ℝ) : ℝ := ∫ x in Ioi 0, unitSurvival a b x ^ 2

/-- Primitive used to majorize the survival tail by an exponential. -/
def expPrimitive (b x : ℝ) : ℝ :=
  -(2 / b) * ((Real.sqrt x + 1 / b) * Real.exp (-(b * Real.sqrt x)))

theorem survival_of_nonneg (a b x : ℝ) (hb : 0 < b) (hx : 0 ≤ x) :
    responseSurvival a b x = unitSurvival a b x := by
  rw [responseSurvival, ScalarCRPSSurvival.survival,
    Taillardat2016SquareRootPointMassLogisticLaw.cdf_of_nonneg a b x hb hx,
    unitSurvival]

theorem sqrt_tendsto_atTop : Tendsto Real.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [Ici_mem_atTop (c ^ 2)] with x hx
  by_cases hc : 0 ≤ c
  · have h := Real.sqrt_le_sqrt hx
    simpa [Real.sqrt_sq hc] using h
  · exact (not_le.mp hc).le.trans (Real.sqrt_nonneg x)

theorem sigmoid_le_exp (z : ℝ) : Real.sigmoid z ≤ Real.exp z := by
  have he : Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp [Real.exp_ne_zero z]
    ring
  rw [he]
  exact div_le_self (Real.exp_pos z).le (by linarith [Real.exp_pos z])

theorem unitSurvival_le_expMajorant (a b x : ℝ) :
    unitSurvival a b x ≤ Real.exp (-a) * Real.exp (-(b * Real.sqrt x)) := by
  calc
    unitSurvival a b x = Real.sigmoid (-(a + b * Real.sqrt x)) := by
      rw [unitSurvival, Real.sigmoid_neg]
    _ ≤ Real.exp (-(a + b * Real.sqrt x)) := sigmoid_le_exp _
    _ = Real.exp (-a) * Real.exp (-(b * Real.sqrt x)) := by
      rw [← Real.exp_add]
      congr 1
      ring

theorem expPrimitive_hasDerivAt (b x : ℝ) (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (expPrimitive b) (Real.exp (-(b * Real.sqrt x))) x := by
  have hr := Real.hasDerivAt_sqrt hx.ne'
  have harg : HasDerivAt (fun x : ℝ => -(b * Real.sqrt x))
      (-(b * (1 / (2 * Real.sqrt x)))) x := (hr.const_mul b).neg
  have hE := (Real.hasDerivAt_exp (-(b * Real.sqrt x))).comp x harg
  have h := (((hr.add_const (1 / b)).mul hE).const_mul (-(2 / b)))
  convert h using 1
  simp only [Function.comp_apply]
  have hr0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hb.ne', hr0]
  ring

theorem expPrimitive_continuous (b : ℝ) : Continuous (expPrimitive b) := by
  unfold expPrimitive
  fun_prop

theorem expPrimitive_tendsto_atTop (b : ℝ) (hb : 0 < b) :
    Tendsto (expPrimitive b) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => b * Real.sqrt x) atTop atTop :=
    sqrt_tendsto_atTop.const_mul_atTop hb
  have h₀ : Tendsto (fun t : ℝ => (t / b + 1 / b) * Real.exp (-t)) atTop (𝓝 0) := by
    have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (1 / b)
    have h₂ := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (1 / b)
    convert h₁.add h₂ using 1
    · funext t
      simp only [pow_one, Function.comp_apply]
      ring
    · simp
  have h := (h₀.comp ht).const_mul (-(2 / b))
  convert h using 1
  · funext x
    simp only [expPrimitive, Function.comp_apply]
    field_simp [hb.ne']
  · simp

theorem exp_neg_sqrt_integrableOn_Ioi (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => Real.exp (-(b * Real.sqrt x))) (Ioi 0) := by
  exact integrableOn_Ioi_deriv_of_nonneg
    (expPrimitive_continuous b).continuousWithinAt
    (fun x hx => expPrimitive_hasDerivAt b x hb hx)
    (fun x _ => (Real.exp_pos (-(b * Real.sqrt x))).le)
    (expPrimitive_tendsto_atTop b hb)

theorem unitSurvival_sq_integrableOn_Ioi (a b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun x => unitSurvival a b x ^ 2) (Ioi 0) := by
  have hmajor := (exp_neg_sqrt_integrableOn_Ioi b hb).const_mul (Real.exp (-a))
  apply hmajor.mono' ((unitSurvival_continuous a b).pow 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hs0 := unitSurvival_nonneg a b x
  have hs1 := unitSurvival_le_one a b x
  have hsquare : unitSurvival a b x ^ 2 ≤ unitSurvival a b x := by nlinarith
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hsquare.trans (unitSurvival_le_expMajorant a b x)

theorem responseSurvival_sq_integrableOn_Ioi (a b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun x => responseSurvival a b x ^ 2) (Ioi 0) := by
  apply (unitSurvival_sq_integrableOn_Ioi a b hb).congr_fun _ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [survival_of_nonneg a b x hb hx.le]

/-- Exact CRPS survival reduction. The remaining tail constant is not evaluated here. -/
theorem score_eq_survival (a b y : ℝ) (hb : 0 < b) (hy : 0 ≤ y) :
    score (Taillardat2016SquareRootPointMassLogisticLaw.law a b) y =
      y - 2 * finiteSurvivalPrimitive a b y + tailConstant a b := by
  letI := Taillardat2016SquareRootPointMassLogisticLaw.law_probability a b hb
  have hzero : ∀ x < (0 : ℝ),
      cdf (Taillardat2016SquareRootPointMassLogisticLaw.law a b) x = 0 := fun x hx =>
    Taillardat2016SquareRootPointMassLogisticLaw.cdf_of_neg a b x hx
  rw [ScalarCRPSSurvival.score_of_threshold_le
    (Taillardat2016SquareRootPointMassLogisticLaw.law a b) hzero hy
    (responseSurvival_sq_integrableOn_Ioi a b hb)]
  have hfin : (∫ x in Ioc 0 y, responseSurvival a b x) = finiteSurvivalPrimitive a b y := by
    rw [← integral_unitSurvival_Ioc a b y hb hy]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact survival_of_nonneg a b x hb hx.1.le
  have htail : (∫ x in Ioi 0, responseSurvival a b x ^ 2) = tailConstant a b := by
    unfold tailConstant
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [survival_of_nonneg a b x hb hx.le]
  change (y - 0 - 2 * (∫ x in Ioc 0 y, responseSurvival a b x)) +
    (∫ x in Ioi 0, responseSurvival a b x ^ 2) = _
  rw [hfin, htail]
  ring

/-- The same score reduction with all observation-dependent dilogarithm terms exposed. -/
theorem score_eq_dilog_finitePart (a b y : ℝ) (hb : 0 < b) (hy : 0 ≤ y) :
    score (Taillardat2016SquareRootPointMassLogisticLaw.law a b) y =
      -y + (4 * Real.sqrt y / b) * LogisticLaw.softplus (a + b * Real.sqrt y) +
        (4 / b ^ 2) * (dilogNegExp (a + b * Real.sqrt y) - dilogNegExp a) +
          tailConstant a b := by
  rw [score_eq_survival a b y hb hy]
  unfold finiteSurvivalPrimitive
  ring

/-- The remaining tail integral is strictly positive. -/
theorem tailConstant_pos (a b : ℝ) (hb : 0 < b) : 0 < tailConstant a b := by
  unfold tailConstant
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _)
    (unitSurvival_sq_integrableOn_Ioi a b hb)).2
  have hs : Function.support (fun x => unitSurvival a b x ^ 2) = univ := by
    apply eq_univ_of_forall
    intro x
    have hpos : 0 < unitSurvival a b x := sub_pos.mpr (Real.sigmoid_lt_one _)
    exact ne_of_gt (sq_pos_of_pos hpos)
  rw [hs]
  simp

/-- At zero observation, the score is exactly the positive upper-tail constant. -/
theorem score_at_zero (a b : ℝ) (hb : 0 < b) :
    score (Taillardat2016SquareRootPointMassLogisticLaw.law a b) 0 = tailConstant a b := by
  rw [score_eq_survival a b 0 hb (le_refl 0), finiteSurvivalPrimitive_zero]
  ring

/-- CRPS is nonnegative for every law and observation, including at the refutation point. -/
theorem score_nonneg (a b y : ℝ) :
    0 ≤ score (Taillardat2016SquareRootPointMassLogisticLaw.law a b) y := by
  unfold score
  exact integral_nonneg fun x => sq_nonneg _

theorem score_at_zero_pos (a b : ℝ) (hb : 0 < b) :
    0 < score (Taillardat2016SquareRootPointMassLogisticLaw.law a b) 0 := by
  rw [score_at_zero a b hb]
  exact tailConstant_pos a b hb

/-- The literal printed Appendix B(k) expression is not the CRPS at the origin case. -/
theorem printedReference_ne_score_at_origin :
    score (Taillardat2016SquareRootPointMassLogisticLaw.law 0 1) 0 ≠
      printedReference 0 1 0 := by
  exact ne_of_gt (printedReference_at_origin_neg.trans
    (score_at_zero_pos 0 1 (by norm_num)))

end

end GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticCRPS
