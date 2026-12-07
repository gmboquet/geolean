import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Rat.BigOperators

/-! Absolute enclosures for the well function and the confined radial Theis solution. -/
namespace GeoLean.Hydrogeology.Theis
open MeasureTheory Set Real
open scoped Interval

noncomputable section

def integrand (x : ℝ) : ℝ := exp (-x) / x

def well (u : ℝ) : ℝ := ∫ x in Ioi u, integrand x

def parameter (transmissivity storage radius elapsed : ℝ) : ℝ :=
  radius ^ 2 * storage / (4 * transmissivity * elapsed)

def drawdown (discharge transmissivity storage radius elapsed : ℝ) : ℝ :=
  discharge / (4 * π * transmissivity) * well (parameter transmissivity storage radius elapsed)

private def coefficient (k : ℕ) : ℝ := (-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)

private def correction (n : ℕ) (a b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, coefficient k * ((b ^ (k + 1) - a ^ (k + 1)) / ((k : ℝ) + 1))

private theorem exp_approx (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |exp (-x) - (1 + x * ∑ k ∈ Finset.range n, coefficient k * x ^ k)| ≤
      x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let f : ℝ → ℝ := fun y => exp ((-1) * y)
  have smooth : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have closed : ContDiffOn ℝ (↑(n + 1) : WithTop ℕ∞) f (Icc 0 x) :=
    (smooth.of_le le_top).contDiffOn
  obtain ⟨y, hy, equation⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx closed
  have poly : taylorWithinEval f n (Icc 0 x) 0 x =
      1 + x * ∑ k ∈ Finset.range n, coefficient k * x ^ k := by
    rw [taylor_within_apply, Finset.sum_range_succ', Finset.mul_sum]
    have diffOn : UniqueDiffOn ℝ (Icc 0 x) := uniqueDiffOn_Icc hx
    have zero_mem : (0 : ℝ) ∈ Icc 0 x := ⟨le_rfl, hx.le⟩
    simp only [iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero,
      pow_zero, mul_one, one_smul, f, mul_zero, exp_zero, add_comm _ (1 : ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change _ • iteratedDerivWithin (i + 1) f (Icc 0 x) 0 = _
    rw [iteratedDerivWithin_eq_iteratedDeriv diffOn (smooth.of_le le_top).contDiffAt zero_mem]
    change _ • iteratedDeriv (i + 1) (fun y : ℝ => exp (-1 * y)) 0 = _
    rw [iteratedDeriv_exp_const_mul]
    simp only [mul_zero, exp_zero, mul_one, smul_eq_mul, coefficient, div_eq_mul_inv, pow_succ x]
    ring
  rw [poly] at equation
  rw [show exp (-x) = f x by simp [f], equation]
  have derivative := congrFun (iteratedDeriv_exp_const_mul (n + 1) (-1)) y
  rw [show f = (fun s : ℝ => exp ((-1) * s)) from rfl, derivative, abs_div, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (exp_pos _).le, sub_zero,
    abs_of_nonneg (pow_nonneg hx.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n+1).factorial : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_of_le_one_left (pow_nonneg hx.le _)
  apply exp_le_one_iff.mpr
  linarith [hy.1]

private theorem exp_approx_integrand (n : ℕ) {x b : ℝ} (hx : 0 < x) (hxb : x ≤ b) :
    |integrand x - (x⁻¹ + ∑ k ∈ Finset.range n, coefficient k * x ^ k)| ≤
      b ^ n / ((n + 1).factorial : ℝ) := by
  have := exp_approx n hx
  have rearrange : integrand x - (x⁻¹ + ∑ k ∈ Finset.range n, coefficient k * x ^ k) =
      (exp (-x) - (1 + x * ∑ k ∈ Finset.range n, coefficient k * x ^ k)) / x := by
    unfold integrand
    field_simp
  rw [rearrange, abs_div, abs_of_pos hx]
  calc
    _ ≤ (x ^ (n + 1) / ((n + 1).factorial : ℝ)) / x :=
      div_le_div_of_nonneg_right this hx.le
    _ = x ^ n / ((n + 1).factorial : ℝ) := by rw [pow_succ]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le hxb _) (by positivity)

private theorem integrand_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable integrand volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact (continuous_exp.comp continuous_neg).continuousOn.div continuous_id.continuousOn
    (fun x hx => (ha.trans_le hx.1).ne')

private theorem approximate_integral (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x⁻¹ + ∑ k ∈ Finset.range n, coefficient k * x ^ k)) =
      log (b / a) + correction n a b := by
  have inverse : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuous_id.continuousOn.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
  have terms (k : ℕ) : IntervalIntegrable (fun x : ℝ => coefficient k * x ^ k) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have poly : IntervalIntegrable (fun x : ℝ => ∑ k ∈ Finset.range n, coefficient k * x ^ k) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add inverse poly,
    integral_inv_of_pos ha (ha.trans_le hab), intervalIntegral.integral_finset_sum (fun i _ => terms i)]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_const_mul, integral_pow]

private theorem finite_bounds (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let mid := log (b / a) + correction n a b
    let err := (b - a) * (b ^ n / ((n + 1).factorial : ℝ))
    mid - err ≤ (∫ x in a..b, integrand x) ∧ (∫ x in a..b, integrand x) ≤ mid + err := by
  let approx := fun x : ℝ => x⁻¹ + ∑ k ∈ Finset.range n, coefficient k * x ^ k
  let err : ℝ := b ^ n / ((n + 1).factorial : ℝ)
  have approxInt : IntervalIntegrable approx volume a b := by
    have poly : Continuous (fun x : ℝ => ∑ k ∈ Finset.range n, coefficient k * x ^ k) := by fun_prop
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuous_id.continuousOn.inv₀ (fun x hx => (ha.trans_le hx.1).ne')).add poly.continuousOn
  have base := integrand_interval ha hab
  have low := intervalIntegral.integral_mono_on hab (approxInt.sub intervalIntegrable_const) base
    (fun x hx => show approx x - err ≤ integrand x from by
      have h := (abs_le.mp (exp_approx_integrand n (ha.trans_le hx.1) hx.2)).1
      dsimp [approx, err]; linarith)
  have high := intervalIntegral.integral_mono_on hab base (approxInt.add intervalIntegrable_const)
    (fun x hx => show integrand x ≤ approx x + err from by
      have h := (abs_le.mp (exp_approx_integrand n (ha.trans_le hx.1) hx.2)).2
      dsimp [approx, err]; linarith)
  rw [intervalIntegral.integral_sub approxInt intervalIntegrable_const, intervalIntegral.integral_const,
    approximate_integral n ha hab] at low
  rw [intervalIntegral.integral_add approxInt intervalIntegrable_const, intervalIntegral.integral_const,
    approximate_integral n ha hab] at high
  exact ⟨low, high⟩

private theorem tail_term_le {b : ℝ} (hb : 0 < b) {x : ℝ} (hx : x ∈ Ioi b) :
    integrand x ≤ exp (-x) / b := by
  exact div_le_div_of_nonneg_left (exp_pos _).le hb hx.le

private theorem tail_bounds {b : ℝ} (hb : 0 < b) :
    IntegrableOn integrand (Ioi b) ∧
    0 ≤ (∫ x in Ioi b, integrand x) ∧ (∫ x in Ioi b, integrand x) ≤ exp (-b) / b := by
  have compare : IntegrableOn (fun x : ℝ => exp (-x) / b) (Ioi b) :=
    (integrableOn_exp_neg_Ioi b).div_const b
  have sign {x : ℝ} (hx : x ∈ Ioi b) : 0 ≤ integrand x :=
    div_nonneg (exp_pos _).le (hb.trans hx).le
  have integ : IntegrableOn integrand (Ioi b) := by
    apply compare.mono'
    · exact ((continuous_exp.comp continuous_neg).measurable.div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sign hx)]
      exact tail_term_le hb hx
  refine ⟨integ, setIntegral_nonneg measurableSet_Ioi (fun _ => sign), ?_⟩
  have upper := setIntegral_mono_on integ compare measurableSet_Ioi (fun _ => tail_term_le hb)
  rw [integral_div, integral_exp_neg_Ioi] at upper
  exact upper

private theorem split_well {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    well a = (∫ x in a..b, integrand x) + ∫ x in Ioi b, integrand x := by
  rw [well, ← Ioc_union_Ioi_eq_Ioi hab,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (integrand_interval ha hab).1
      (tail_bounds (ha.trans_le hab)).1, intervalIntegral.integral_of_le hab]

private theorem exp_tail : exp (-(16 : ℝ)) / 16 ≤ ((3 : ℝ) / 8) ^ 16 / 16 := by
  rw [show -(16 : ℝ) = (16 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le
    (exp_neg_one_lt_d9.le.trans (by norm_num)) _) (by norm_num)

private theorem log_range (k : ℕ) {u x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (normal : 16 / u = 2 ^ k * (1 - x)) :
    let series := ∑ i ∈ Finset.range 40, x ^ (i + 1) / ((i : ℝ) + 1)
    let error := x ^ 41 / (1 - x)
    (k : ℝ) * 0.6931471803 - series - error ≤ log (16 / u) ∧
      log (16 / u) ≤ (k : ℝ) * 0.6931471808 - series + error := by
  have hsmall : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have logApprox := abs_log_sub_add_sum_range_le hsmall 40
  rw [abs_of_nonneg hx] at logApprox
  have bounds := abs_le.mp logApprox
  have low := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg k : (0 : ℝ) ≤ ↑k)
  have high := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg k : (0 : ℝ) ≤ ↑k)
  rw [normal, log_mul (by positivity) (by linarith : 1 - x ≠ 0), log_pow]
  constructor <;> dsimp <;> linarith

end

/-! The producer can choose wider bounds. The checker computes its own exact rational enclosure. -/

def correctionQ (u : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 64, (-1 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) *
    ((16 ^ (k + 1) - u ^ (k + 1)) / ((k : ℚ) + 1))

def wellBounds (u x : ℚ) (k : ℕ) : ℚ × ℚ :=
  let expError := (16 - u) * (16 ^ 64 / (Nat.factorial 65 : ℚ))
  let sum := ∑ i ∈ Finset.range 40, x ^ (i + 1) / ((i : ℚ) + 1)
  let logError := x ^ 41 / (1 - x)
  let common := correctionQ u - sum
  (max 0 (k * (6931471803 / 10000000000) + common - logError - expError),
    k * (6931471808 / 10000000000) + common + logError + expError + (3 / 8) ^ 16 / 16)

theorem wellBounds_sound (u x : ℚ) (k : ℕ) (hu : 0 < u) (hb : u ≤ 16)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (normal : 16 / u = 2 ^ k * (1 - x)) :
    ((wellBounds u x k).1 : ℝ) ≤ well (u : ℝ) ∧ well (u : ℝ) ≤ ((wellBounds u x k).2 : ℝ) := by
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hbR : (u : ℝ) ≤ 16 := by exact_mod_cast hb
  have hxR : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hxR' : (x : ℝ) ≤ 1 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le.mpr hx' : (x : ℝ) ≤ ↑(1 / 2 : ℚ))
  have normR : 16 / (u : ℝ) = 2 ^ k * (1 - (x : ℝ)) := by exact_mod_cast normal
  obtain ⟨finLow, finHigh⟩ := finite_bounds 64 huR hbR
  obtain ⟨logLow, logHigh⟩ := log_range k hxR hxR' normR
  obtain ⟨_, tailLow, tailHigh⟩ := tail_bounds (b := 16) (by norm_num)
  have totalPositive : 0 ≤ well (u : ℝ) := (tail_bounds huR).2.1
  have castCorrection : (correctionQ u : ℝ) = correction 64 (u : ℝ) 16 := by
    simp only [correctionQ, correction, coefficient, Rat.cast_sum, Rat.cast_mul, Rat.cast_div,
      Rat.cast_sub, Rat.cast_add, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
  dsimp only [wellBounds] at *
  push_cast
  rw [castCorrection]
  constructor
  · apply max_le totalPositive
    rw [split_well huR hbR]
    linarith only [finLow, logLow, tailLow]
  · rw [split_well huR hbR]
    linarith only [finHigh, logHigh, tailHigh, exp_tail]

structure Model where
  discharge : ℚ
  transmissivity : ℚ
  storage : ℚ
  radius : ℚ
  elapsed : ℚ
  initialHead : ℚ

structure Enclosure where
  u : ℚ
  x : ℚ
  k : ℕ
  wellLower : ℚ
  wellUpper : ℚ
  drawdownLower : ℚ
  drawdownUpper : ℚ
  headLower : ℚ
  headUpper : ℚ

def piLower : ℚ := 3141592 / 1000000
def piUpper : ℚ := 3141593 / 1000000

def Admissible (m : Model) (p : Enclosure) : Prop :=
  let w := wellBounds p.u p.x p.k
  m.discharge > 0 ∧ m.transmissivity > 0 ∧ m.radius > 0 ∧ m.elapsed > 0 ∧ m.storage > 0 ∧
  p.u = m.radius ^ 2 * m.storage / (4 * m.transmissivity * m.elapsed) ∧
  (1 / 2 ^ 40 : ℚ) ≤ p.u ∧ p.u ≤ 16 ∧ p.k ≤ 44 ∧ 0 ≤ p.x ∧ p.x ≤ 1 / 2 ∧
  16 / p.u = 2 ^ p.k * (1 - p.x) ∧
  0 ≤ p.wellLower ∧ p.wellLower ≤ w.1 ∧ w.2 ≤ p.wellUpper ∧
  p.drawdownLower ≤ m.discharge / (4 * piUpper * m.transmissivity) * p.wellLower ∧
  m.discharge / (4 * piLower * m.transmissivity) * p.wellUpper ≤ p.drawdownUpper ∧
  p.headLower ≤ m.initialHead - p.drawdownUpper ∧ m.initialHead - p.drawdownLower ≤ p.headUpper

instance (m : Model) (p : Enclosure) : Decidable (Admissible m p) := by
  unfold Admissible
  infer_instance

def Encloses (m : Model) (p : Enclosure) : Prop :=
  let w := well (parameter m.transmissivity m.storage m.radius m.elapsed)
  let s := drawdown m.discharge m.transmissivity m.storage m.radius m.elapsed
  (p.wellLower : ℝ) ≤ w ∧ w ≤ (p.wellUpper : ℝ) ∧
  (p.drawdownLower : ℝ) ≤ s ∧ s ≤ (p.drawdownUpper : ℝ) ∧
  (p.headLower : ℝ) ≤ (m.initialHead : ℝ) - s ∧ (m.initialHead : ℝ) - s ≤ (p.headUpper : ℝ)

theorem enclosure_sound {m : Model} {p : Enclosure} (h : Admissible m p) : Encloses m p := by
  obtain ⟨flow, transmissivity, _, _, _, u, minU, maxU, _, x, xHalf, reduction, nonnegative,
    lowerW, upperW, lowerS, upperS, lowerH, upperH⟩ := h
  have uPositive : 0 < p.u := (by norm_num : (0 : ℚ) < 1 / 2 ^ 40).trans_le minU
  have parameter_eq : (p.u : ℝ) = parameter m.transmissivity m.storage m.radius m.elapsed := by
    unfold parameter
    exact_mod_cast u
  obtain ⟨wLow, wHigh⟩ := wellBounds_sound p.u p.x p.k uPositive maxU x xHalf reduction
  have lowerW' : (p.wellLower : ℝ) ≤ well (p.u : ℝ) := (Rat.cast_le.mpr lowerW).trans wLow
  have upperW' : well (p.u : ℝ) ≤ (p.wellUpper : ℝ) := wHigh.trans (Rat.cast_le.mpr upperW)
  have lowerNonnegative : (0 : ℝ) ≤ (p.wellLower : ℝ) := by exact_mod_cast nonnegative
  have wellNonnegative := lowerNonnegative.trans lowerW'
  have tPositive : 0 < (m.transmissivity : ℝ) := by exact_mod_cast transmissivity
  have qPositive : 0 < (m.discharge : ℝ) := by exact_mod_cast flow
  have piLo : (piLower : ℝ) ≤ π := by convert pi_gt_d6.le using 1; norm_num [piLower]
  have piHi : π ≤ (piUpper : ℝ) := by convert pi_lt_d6.le using 1; norm_num [piUpper]
  have loPositive : 0 < (piLower : ℝ) := by norm_num [piLower]
  have loFactor : (m.discharge : ℝ) / (4 * (piUpper : ℝ) * (m.transmissivity : ℝ)) ≤
      (m.discharge : ℝ) / (4 * π * (m.transmissivity : ℝ)) := by
    apply div_le_div_of_nonneg_left qPositive.le (by positivity)
    gcongr
  have hiFactor : (m.discharge : ℝ) / (4 * π * (m.transmissivity : ℝ)) ≤
      (m.discharge : ℝ) / (4 * (piLower : ℝ) * (m.transmissivity : ℝ)) := by
    apply div_le_div_of_nonneg_left qPositive.le (by positivity)
    gcongr
  have low : (p.drawdownLower : ℝ) ≤ drawdown m.discharge m.transmissivity m.storage m.radius m.elapsed := by
    unfold drawdown
    rw [← parameter_eq]
    apply le_trans _ (mul_le_mul loFactor lowerW' lowerNonnegative (by positivity))
    exact_mod_cast lowerS
  have high : drawdown m.discharge m.transmissivity m.storage m.radius m.elapsed ≤ (p.drawdownUpper : ℝ) := by
    unfold drawdown
    rw [← parameter_eq]
    apply le_trans (mul_le_mul hiFactor upperW' wellNonnegative (by positivity))
    exact_mod_cast upperS
  have headLo : (p.headLower : ℝ) ≤ (m.initialHead : ℝ) - (p.drawdownUpper : ℝ) := by exact_mod_cast lowerH
  have headHi : (m.initialHead : ℝ) - (p.drawdownLower : ℝ) ≤ (p.headUpper : ℝ) := by exact_mod_cast upperH
  rw [parameter_eq] at lowerW' upperW'
  exact ⟨lowerW', upperW', low, high, headLo.trans (sub_le_sub_left high _),
    (sub_le_sub_left low _).trans headHi⟩

end GeoLean.Hydrogeology.Theis
