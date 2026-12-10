import GeoLean.Statistics.LogisticLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dilogarithm calculus for Taillardat et al. Appendix B(k)

On the real negative-exponential branch, the dilogarithm is represented by
its softplus integral and its value at zero. Its derivative and reflection
identity are proved directly. A finite square-root logistic survival integral
then has an elementary endpoint primitive.

The printed Appendix B(k) expression is retained separately for comparison;
this module does not assert that it is the CRPS.
-/

namespace GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticDilog

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- Real branch of `Li₂(-exp u)`, normalized by `Li₂(-1) = -π²/12`. -/
def dilogNegExp (u : ℝ) : ℝ :=
  -(Real.pi ^ 2) / 12 - ∫ t in (0 : ℝ)..u, LogisticLaw.softplus t

/-- Survival of the unsquared logistic coordinate at `sqrt x`. -/
def unitSurvival (a b x : ℝ) : ℝ := 1 - Real.sigmoid (a + b * Real.sqrt x)

/-- Primitive of `unitSurvival` on the positive response half-line. -/
def finiteSurvivalPrimitive (a b x : ℝ) : ℝ :=
  x - (2 / b) * (Real.sqrt x * LogisticLaw.softplus (a + b * Real.sqrt x)) +
    (2 / b ^ 2) * (dilogNegExp a - dilogNegExp (a + b * Real.sqrt x))

/-- Literal transcription of the score expression printed in Appendix B(k). -/
def printedReference (a b y : ℝ) : ℝ :=
  (1 / b ^ 2) * (4 * dilogNegExp (a + b * Real.sqrt y) - 2 * dilogNegExp a -
    2 * LogisticLaw.softplus a -
    2 * b * Real.sqrt y * LogisticLaw.softplus (a + b * Real.sqrt y)) +
      a * (a + 2) / b ^ 2 - y

theorem softplus_continuous : Continuous LogisticLaw.softplus :=
  Differentiable.continuous fun x => (LogisticLaw.softplus_hasDerivAt x).differentiableAt

theorem unitSurvival_continuous (a b : ℝ) : Continuous (unitSurvival a b) := by
  unfold unitSurvival
  fun_prop

theorem dilogNegExp_zero : dilogNegExp 0 = -(Real.pi ^ 2) / 12 := by
  simp [dilogNegExp]

theorem dilogNegExp_hasDerivAt (u : ℝ) :
    HasDerivAt dilogNegExp (-LogisticLaw.softplus u) u := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (softplus_continuous.intervalIntegrable 0 u)
    softplus_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    softplus_continuous.continuousAt
  simpa only [dilogNegExp, Pi.sub_apply, zero_sub] using
    (hasDerivAt_const u (-(Real.pi ^ 2) / 12)).sub h

theorem dilogNegExp_differentiable : Differentiable ℝ dilogNegExp := fun u =>
  (dilogNegExp_hasDerivAt u).differentiableAt

theorem dilogNegExp_continuous : Continuous dilogNegExp :=
  dilogNegExp_differentiable.continuous

/-- Reflection identity `D(u) + D(-u) = -u²/2 - π²/6`. -/
theorem dilogNegExp_reflection (u : ℝ) :
    dilogNegExp u + dilogNegExp (-u) = -u ^ 2 / 2 - Real.pi ^ 2 / 6 := by
  let G := fun z : ℝ => dilogNegExp z + dilogNegExp (-z) + z ^ 2 / 2
  have hderiv (z : ℝ) : HasDerivAt G 0 z := by
    have h₁ := dilogNegExp_hasDerivAt z
    have h₂ := (dilogNegExp_hasDerivAt (-z)).comp z (hasDerivAt_neg' z)
    have h₃ := (hasDerivAt_id z).mul ((hasDerivAt_id z).div_const 2)
    convert (h₁.add h₂).add h₃ using 1
    · funext x
      simp only [G, Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq]
      ring
    · simp only [id_eq, LogisticLaw.softplus_neg]
      ring
  have hconst := is_const_of_deriv_eq_zero
    (fun z => (hderiv z).differentiableAt) (fun z => (hderiv z).deriv) u 0
  have hzero : G 0 = -(Real.pi ^ 2) / 6 := by
    simp [G, dilogNegExp_zero]
    ring
  rw [hzero] at hconst
  change G u = _ at hconst
  simp only [G] at hconst
  linear_combination hconst

theorem unitSurvival_eq_inv (a b x : ℝ) :
    unitSurvival a b x = 1 / (1 + Real.exp (a + b * Real.sqrt x)) := by
  rw [unitSurvival, ← Real.sigmoid_neg]
  simp [Real.sigmoid_def]

theorem unitSurvival_nonneg (a b x : ℝ) : 0 ≤ unitSurvival a b x :=
  sub_nonneg.mpr (Real.sigmoid_lt_one _).le

theorem unitSurvival_le_one (a b x : ℝ) : unitSurvival a b x ≤ 1 := by
  exact sub_le_self 1 (Real.sigmoid_nonneg _)

theorem finiteSurvivalPrimitive_hasDerivAt (a b x : ℝ) (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (finiteSurvivalPrimitive a b) (unitSurvival a b x) x := by
  have hr := Real.hasDerivAt_sqrt hx.ne'
  have hv : HasDerivAt (fun x : ℝ => a + b * Real.sqrt x)
      (b * (1 / (2 * Real.sqrt x))) x := (hr.const_mul b).const_add a
  have hL := (LogisticLaw.softplus_hasDerivAt (a + b * Real.sqrt x)).comp x hv
  have hD := (dilogNegExp_hasDerivAt (a + b * Real.sqrt x)).comp x hv
  have h := ((hasDerivAt_id x).sub ((hr.mul hL).const_mul (2 / b))).add
    (((hasDerivAt_const x (dilogNegExp a)).sub hD).const_mul (2 / b ^ 2))
  convert h using 1
  simp only [unitSurvival, Function.comp_apply]
  have hr0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hb.ne', hr0]
  ring

theorem finiteSurvivalPrimitive_continuous (a b : ℝ) :
    Continuous (finiteSurvivalPrimitive a b) := by
  have hD := dilogNegExp_continuous
  have hL := softplus_continuous
  unfold finiteSurvivalPrimitive
  fun_prop

theorem finiteSurvivalPrimitive_zero (a b : ℝ) : finiteSurvivalPrimitive a b 0 = 0 := by
  simp [finiteSurvivalPrimitive]

/-- Exact finite survival area, including the observation-dependent dilogarithm terms. -/
theorem integral_unitSurvival_Ioc (a b y : ℝ) (hb : 0 < b) (hy : 0 ≤ y) :
    (∫ x in Ioc 0 y, unitSurvival a b x) = finiteSurvivalPrimitive a b y := by
  rw [← intervalIntegral.integral_of_le hy]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy
    (finiteSurvivalPrimitive_continuous a b).continuousOn
    (fun x hx => finiteSurvivalPrimitive_hasDerivAt a b x hb hx.1)
    ((unitSurvival_continuous a b).intervalIntegrable 0 y),
    finiteSurvivalPrimitive_zero, sub_zero]

/-- The printed expression is strictly negative at `a = 0`, `b = 1`, `y = 0`. -/
theorem printedReference_at_origin :
    printedReference 0 1 0 = -Real.pi ^ 2 / 6 - 2 * Real.log 2 := by
  simp [printedReference, dilogNegExp_zero, LogisticLaw.softplus]
  ring

theorem printedReference_at_origin_neg : printedReference 0 1 0 < 0 := by
  rw [printedReference_at_origin]
  have hpi : 0 < Real.pi ^ 2 / 6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end

end GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticDilog
