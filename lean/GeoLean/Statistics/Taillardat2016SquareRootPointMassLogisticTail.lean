import GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticCRPS
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Basel and tail-limit evaluation for Taillardat et al. Appendix B(k)

The squared-response tail is evaluated by a primitive in the logistic coordinate.
The logarithm power series and Basel's sum evaluate the negative-softplus area;
this proves `dilogNegExp` tends to zero at negative infinity. Reflection then
computes the tail primitive's limit. Transport through `a + b * sqrt x` and the
improper fundamental theorem evaluate the original `tailConstant` exactly.

The existing refutation of the literal printed formula is imported unchanged.
The corrected score theorem below is instead composed from
`score_eq_dilog_finitePart` and the independently evaluated tail.

## Failed derivations retained

* Reflection alone does **not** prove `dilogNegExp (-t) → 0`: it only relates
  that limit to the positive branch. The abandoned reflection-only route is why
  the explicit power-series/Basel normalization is proved here.
* The elementary estimate `softplus (-t) ≤ exp (-t)` gives only an upper bound
  for `logisticTailArea`; it cannot prove nonnegativity. The successful route
  uses the sharp inequality `r / (1 + r) ≤ log (1 + r)` with `r = exp (-t)`.
* A direct change-of-variables proof on the improper integral was abandoned in
  favor of an explicit primitive in the original `x` coordinate. This avoids
  assuming either a separate improper substitution theorem or the candidate
  closed form before its derivative and limits have been verified.
-/

namespace GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticTail

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

open Taillardat2016SquareRootPointMassLogisticDilog
open Taillardat2016SquareRootPointMassLogisticCRPS

/-- The alternating Basel sum, in the indexing used by `log (1 + exp (-t))`. -/
theorem hasSum_alternating_sq :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 2
  have hz : HasSum f (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff'
      (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
    simpa [f] using h
  have hs : Summable f := hz.summable
  have he : Summable (fun n => f (2 * n)) := by
    exact hs.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable (fun n => f (2 * n + 1)) := by
    exact hs.comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (two_ne_zero' ℕ)))
  have ho_val : HasSum (fun n => f (2 * n + 1)) (Real.pi ^ 2 / 24) := by
    have h := hz.mul_left (1 / 4 : ℝ)
    convert h using 1
    · funext n
      simp only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
      ring
    · ring
  have he_val : HasSum (fun n => f (2 * n)) (Real.pi ^ 2 / 8) := by
    have hsum := he.hasSum.even_add_odd ho_val
    have hvalue := hz.unique hsum
    have hodd : ∑' n, f (2 * n) = Real.pi ^ 2 / 8 := by linarith
    rw [← hodd]
    exact he.hasSum
  have halt : HasSum (fun n => (-1 : ℝ) ^ n * f n)
      (Real.pi ^ 2 / 8 - Real.pi ^ 2 / 24) := by
    apply HasSum.even_add_odd
    · simpa [even_two, Even.neg_pow] using he_val
    · convert ho_val.neg using 1
      funext n
      simp [pow_add, pow_mul]
  convert halt using 1
  · funext n
    simp only [f]
    ring
  · ring

/-- Signed logarithm-series terms, chosen to sum to `softplus (-t)`. -/
def softplusTerm (n : ℕ) (t : ℝ) : ℝ :=
  -((-Real.exp (-t)) ^ (n + 1) / ((n : ℝ) + 1))

theorem softplusTerm_eq (n : ℕ) (t : ℝ) :
    softplusTerm n t = ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) *
      Real.exp (-((n : ℝ) + 1) * t) := by
  rw [softplusTerm, neg_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem hasSum_softplusTerm {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => softplusTerm n t) (LogisticLaw.softplus (-t)) := by
  have habs : |-Real.exp (-t)| < 1 := by
    rw [abs_neg, Real.abs_exp]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one habs).neg
  simpa only [softplusTerm, sub_neg_eq_add, neg_neg, LogisticLaw.softplus] using h

theorem integrableOn_softplusTerm (n : ℕ) :
    IntegrableOn (softplusTerm n) (Ioi 0) := by
  have h : (-((n : ℝ) + 1)) < 0 := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith
  have hi := (integrableOn_exp_mul_Ioi h 0).const_mul
    ((-1 : ℝ) ^ n / ((n : ℝ) + 1))
  exact IntegrableOn.congr_fun hi (fun t _ => (softplusTerm_eq n t).symm) measurableSet_Ioi

theorem integral_softplusTerm (n : ℕ) :
    (∫ t in Ioi 0, softplusTerm n t) = (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by
  have h : (-((n : ℝ) + 1)) < 0 := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => softplusTerm_eq n t),
    integral_const_mul, integral_exp_mul_Ioi h]
  simp
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [show -1 + -(n : ℝ) = -((n : ℝ) + 1) by ring]
  field_simp [hn]

theorem integral_norm_softplusTerm (n : ℕ) :
    (∫ t in Ioi 0, ‖softplusTerm n t‖) = 1 / ((n : ℝ) + 1) ^ 2 := by
  have hnorm : ∀ t ∈ Ioi (0 : ℝ), ‖softplusTerm n t‖ =
      Real.exp (-((n : ℝ) + 1) * t) / ((n : ℝ) + 1) := by
    intro t _
    rw [softplusTerm_eq, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg hn.le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hnorm, integral_div]
  have h : (-((n : ℝ) + 1)) < 0 := by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith
  rw [integral_exp_mul_Ioi h]
  simp
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [show -1 + -(n : ℝ) = -((n : ℝ) + 1) by ring]
  field_simp [hn]

/-- Termwise integration and Basel evaluate the negative-half-line softplus area. -/
theorem integral_softplus_neg_Ioi :
    (∫ t in Ioi 0, LogisticLaw.softplus (-t)) = Real.pi ^ 2 / 12 := by
  have hsum : Summable (fun n => ∫ t in Ioi 0, ‖softplusTerm n t‖) := by
    have hz : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      have h := (hasSum_nat_add_iff'
        (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).2 hasSum_zeta_two
      simpa using h
    exact hz.summable.congr (fun n => (integral_norm_softplusTerm n).symm)
  have hswap := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ))) integrableOn_softplusTerm hsum
  calc
    (∫ t in Ioi 0, LogisticLaw.softplus (-t)) =
        ∫ t in Ioi 0, ∑' n, softplusTerm n t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact (hasSum_softplusTerm ht).tsum_eq.symm
    _ = ∑' n, ∫ t in Ioi 0, softplusTerm n t := hswap.symm
    _ = Real.pi ^ 2 / 12 := by
      simp_rw [integral_softplusTerm]
      exact hasSum_alternating_sq.tsum_eq

theorem softplus_nonneg (z : ℝ) : 0 ≤ LogisticLaw.softplus z := by
  exact Real.log_nonneg (by linarith [Real.exp_pos z])

theorem softplus_le_exp (z : ℝ) : LogisticLaw.softplus z ≤ Real.exp z := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp z by positivity)
  dsimp [LogisticLaw.softplus]
  linarith

theorem softplus_integrableOn_Iic : IntegrableOn LogisticLaw.softplus (Iic 0) := by
  apply (integrableOn_exp_Iic 0).mono' softplus_continuous.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with z _
  rw [Real.norm_of_nonneg (softplus_nonneg z)]
  exact softplus_le_exp z

theorem integral_softplus_Iic :
    (∫ t in Iic 0, LogisticLaw.softplus t) = Real.pi ^ 2 / 12 := by
  have h := integral_comp_neg_Ioi 0 LogisticLaw.softplus
  simp only [neg_zero] at h
  rw [← h]
  exact integral_softplus_neg_Ioi

/-- The Basel normalization gives the missing dilogarithm tail limit. -/
theorem dilogNegExp_tendsto_atBot : Tendsto dilogNegExp atBot (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Iic 0 softplus_integrableOn_Iic
    tendsto_id).const_add (-(Real.pi ^ 2) / 12)
  convert h using 1
  · funext u
    simp only [id_eq]
    rw [dilogNegExp, intervalIntegral.integral_symm]
    ring
  · rw [integral_softplus_Iic]
    ring

/-- Logistic survival in the unsquared coordinate. -/
def logisticSurvival (t : ℝ) : ℝ := Real.sigmoid (-t)

theorem unitSurvival_eq_logisticSurvival (a b x : ℝ) :
    unitSurvival a b x = logisticSurvival (a + b * Real.sqrt x) := by
  rw [unitSurvival, logisticSurvival, Real.sigmoid_neg]

theorem logisticSurvival_nonneg (t : ℝ) : 0 ≤ logisticSurvival t :=
  Real.sigmoid_nonneg _

theorem logisticSurvival_le_exp_neg (t : ℝ) : logisticSurvival t ≤ Real.exp (-t) := by
  exact Taillardat2016SquareRootPointMassLogisticCRPS.sigmoid_le_exp (-t)

theorem logisticSurvival_hasDerivAt (t : ℝ) :
    HasDerivAt logisticSurvival (-logisticSurvival t + logisticSurvival t ^ 2) t := by
  have h := (Real.hasDerivAt_sigmoid (-t)).comp t (hasDerivAt_neg' t)
  convert h using 1
  simp only [logisticSurvival]
  ring

/-- Area of the squared logistic survival above `t`. -/
def logisticTailArea (t : ℝ) : ℝ :=
  LogisticLaw.softplus t - t - logisticSurvival t

theorem logisticTailArea_eq (t : ℝ) :
    logisticTailArea t = LogisticLaw.softplus (-t) - logisticSurvival t := by
  rw [logisticTailArea, LogisticLaw.softplus_neg]

theorem logisticSurvival_le_softplus_neg (t : ℝ) :
    logisticSurvival t ≤ LogisticLaw.softplus (-t) := by
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have hden : 0 < 1 + r := by positivity
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
  rw [Real.log_inv] at h
  have hid : (1 + r)⁻¹ - 1 = -r / (1 + r) := by
    field_simp [hden.ne']
    ring
  rw [hid] at h
  have hneg : -r / (1 + r) = -(r / (1 + r)) := by ring
  rw [hneg] at h
  have hfrac : r / (1 + r) ≤ Real.log (1 + r) := by linarith
  have hq : logisticSurvival t = r / (1 + r) := by
    rw [logisticSurvival, Real.sigmoid_def]
    simp only [neg_neg]
    dsimp [r]
    field_simp [Real.exp_ne_zero (-t)]
    rw [add_mul, one_mul, ← Real.exp_add]
    simp
    ring
  rw [hq]
  exact hfrac

theorem logisticTailArea_nonneg (t : ℝ) : 0 ≤ logisticTailArea t := by
  rw [logisticTailArea_eq]
  exact sub_nonneg.mpr (logisticSurvival_le_softplus_neg t)

theorem logisticTailArea_le_exp_neg (t : ℝ) : logisticTailArea t ≤ Real.exp (-t) := by
  rw [logisticTailArea_eq]
  have hs := softplus_le_exp (-t)
  have hq := logisticSurvival_nonneg t
  linarith

theorem logisticTailArea_hasDerivAt (t : ℝ) :
    HasDerivAt logisticTailArea (-logisticSurvival t ^ 2) t := by
  have h := ((LogisticLaw.softplus_hasDerivAt t).sub (hasDerivAt_id t)).sub
    (logisticSurvival_hasDerivAt t)
  convert h using 1
  have hs : Real.sigmoid t = 1 - logisticSurvival t := by
    rw [logisticSurvival, Real.sigmoid_neg]
    ring
  simp only [hs]
  ring

theorem logisticTailArea_boundary_tendsto (a : ℝ) :
    Tendsto (fun t => (t - a) * logisticTailArea t) atTop (𝓝 0) := by
  have hg : Tendsto (fun t : ℝ => (t - a) * Real.exp (-t)) atTop (𝓝 0) := by
    have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hexp := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    convert hpow.sub (hexp.const_mul a) using 1
    · funext t
      simp only [pow_one, Function.comp_apply]
      ring
    · simp
  apply squeeze_zero' (g := fun t : ℝ => (t - a) * Real.exp (-t)) _ _ hg
  · filter_upwards [Ici_mem_atTop a] with t ht
    exact mul_nonneg (sub_nonneg.mpr ht) (logisticTailArea_nonneg t)
  · filter_upwards [Ici_mem_atTop a] with t ht
    exact mul_le_mul_of_nonneg_left (logisticTailArea_le_exp_neg t) (sub_nonneg.mpr ht)

/-- Primitive of `(t - a) * logisticSurvival t ^ 2`. -/
def logisticTailCore (a t : ℝ) : ℝ :=
  -dilogNegExp t - t ^ 2 / 2 + LogisticLaw.softplus (-t) -
    (t - a) * logisticTailArea t

theorem logisticTailCore_hasDerivAt (a t : ℝ) :
    HasDerivAt (logisticTailCore a) ((t - a) * logisticSurvival t ^ 2) t := by
  have hn := (LogisticLaw.softplus_hasDerivAt (-t)).comp t (hasDerivAt_neg' t)
  have hn' : HasDerivAt (fun t => LogisticLaw.softplus (-t)) (-logisticSurvival t) t := by
    convert hn using 1
    simp only [logisticSurvival]
    ring
  have hp := ((dilogNegExp_hasDerivAt t).neg.sub
    (((hasDerivAt_id t).pow 2).div_const 2)).add hn'
  have hp' : HasDerivAt
      (fun t => -dilogNegExp t - t ^ 2 / 2 + LogisticLaw.softplus (-t))
      (LogisticLaw.softplus t - t - logisticSurvival t) t := by
    convert hp using 1 <;> simp only [id_eq, Nat.cast_ofNat] <;> ring
  have hm := ((hasDerivAt_id t).sub_const a).mul (logisticTailArea_hasDerivAt t)
  convert hp'.sub hm using 1
  simp only [logisticTailArea, id_eq]
  ring

theorem logisticTailCore_eq_reflected (a t : ℝ) :
    logisticTailCore a t = Real.pi ^ 2 / 6 + dilogNegExp (-t) +
      LogisticLaw.softplus (-t) - (t - a) * logisticTailArea t := by
  rw [logisticTailCore]
  linear_combination -dilogNegExp_reflection t

/-- Reflection and the Basel/tail limits evaluate the primitive at infinity. -/
theorem logisticTailCore_tendsto_atTop (a : ℝ) :
    Tendsto (logisticTailCore a) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have hd := dilogNegExp_tendsto_atBot.comp tendsto_neg_atTop_atBot
  have hs := LogisticLaw.softplus_tendsto_atBot.comp tendsto_neg_atTop_atBot
  have hc : Tendsto (fun _ : ℝ => Real.pi ^ 2 / 6) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    tendsto_const_nhds
  have h := ((hc.add hd).add hs).sub (logisticTailArea_boundary_tendsto a)
  convert h using 1
  · funext t
    simpa only [Function.comp_apply] using logisticTailCore_eq_reflected a t
  · ring

/-- The tail primitive in the original squared response coordinate. -/
def responseTailPrimitive (a b x : ℝ) : ℝ :=
  (2 / b ^ 2) * logisticTailCore a (a + b * Real.sqrt x)

theorem responseTailPrimitive_hasDerivAt (a b x : ℝ) (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (responseTailPrimitive a b) (unitSurvival a b x ^ 2) x := by
  have hr := Real.hasDerivAt_sqrt hx.ne'
  have hv : HasDerivAt (fun x : ℝ => a + b * Real.sqrt x)
      (b * (1 / (2 * Real.sqrt x))) x := (hr.const_mul b).const_add a
  have h := ((logisticTailCore_hasDerivAt a (a + b * Real.sqrt x)).comp x hv).const_mul
    (2 / b ^ 2)
  convert h using 1
  rw [unitSurvival_eq_logisticSurvival]
  have hr0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hb.ne', hr0]
  ring

theorem responseTailPrimitive_continuous (a b : ℝ) : Continuous (responseTailPrimitive a b) := by
  have hc : Continuous (logisticTailCore a) := Differentiable.continuous
    (fun t => (logisticTailCore_hasDerivAt a t).differentiableAt)
  unfold responseTailPrimitive
  fun_prop

theorem responseTailPrimitive_tendsto_atTop (a b : ℝ) (hb : 0 < b) :
    Tendsto (responseTailPrimitive a b) atTop (𝓝 ((2 / b ^ 2) * (Real.pi ^ 2 / 6))) := by
  have ht : Tendsto (fun x : ℝ => a + b * Real.sqrt x) atTop atTop := by
    simpa only [add_comm] using tendsto_atTop_add_const_right atTop a
      (sqrt_tendsto_atTop.const_mul_atTop hb)
  have h := ((logisticTailCore_tendsto_atTop a).comp ht).const_mul (2 / b ^ 2)
  simpa only [responseTailPrimitive, Function.comp_apply] using h

theorem responseTailPrimitive_zero (a b : ℝ) :
    responseTailPrimitive a b 0 = (2 / b ^ 2) *
      (-dilogNegExp a - a ^ 2 / 2 + LogisticLaw.softplus (-a)) := by
  simp [responseTailPrimitive, logisticTailCore]

/-- The explicit B(k) upper-tail constant, including the Basel/tail-limit step. -/
theorem tailConstant_eq (a b : ℝ) (hb : 0 < b) :
    tailConstant a b = (a * (a + 2) + Real.pi ^ 2 / 3 + 2 * dilogNegExp a -
      2 * LogisticLaw.softplus a) / b ^ 2 := by
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg
    (responseTailPrimitive_continuous a b).continuousWithinAt
    (fun x hx => responseTailPrimitive_hasDerivAt a b x hb hx)
    (fun x _ => sq_nonneg (unitSurvival a b x))
    (responseTailPrimitive_tendsto_atTop a b hb)
  rw [tailConstant, hi, responseTailPrimitive_zero, LogisticLaw.softplus_neg]
  field_simp [hb.ne']
  ring

/-- Corrected closed form obtained by composing the tail evaluation with the finite part. -/
theorem score_eq_correctedClosedForm (a b y : ℝ) (hb : 0 < b) (hy : 0 ≤ y) :
    ContinuousRankedProbabilityScore.score
      (Taillardat2016SquareRootPointMassLogisticLaw.law a b) y =
      -y + (4 * Real.sqrt y / b) * LogisticLaw.softplus (a + b * Real.sqrt y) +
        (4 * dilogNegExp (a + b * Real.sqrt y) - 2 * dilogNegExp a +
          a * (a + 2) + Real.pi ^ 2 / 3 - 2 * LogisticLaw.softplus a) / b ^ 2 := by
  rw [score_eq_dilog_finitePart a b y hb hy, tailConstant_eq a b hb]
  field_simp [hb.ne']
  ring

end

end GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticTail
