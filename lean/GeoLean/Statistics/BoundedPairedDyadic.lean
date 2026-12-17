import GeoLean.Analysis
import GeoLean.Statistics.Risk
import Mathlib.Data.Nat.Sqrt

/-!
# Exact dyadic certificates for weighted bounded paired effects

Independence is a study-design hypothesis within each contrast. The
simultaneous result uses a finite union bound on the same probability
measure and permits dependence between the contrasts.
-/

namespace GeoLean.Statistics.BoundedPairedDyadic

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

/-- The dyadic tail used by the runtime, written as an exact positive fraction. -/
def tail (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ k

/-- Bound the selected dyadic tail by the exact rational risk using integer arithmetic. -/
theorem tail_le_risk_of_shift (numerator denominator k : ℕ) (den_pos : 0 < denominator)
    (shift : denominator ≤ numerator * 2 ^ k) :
    tail k ≤ (numerator : ℝ) / (denominator : ℝ) := by
  have denR : 0 < (denominator : ℝ) := by exact_mod_cast den_pos
  unfold tail
  apply (div_le_div_iff₀ (by positivity) denR).2
  simpa only [one_mul] using
    (show (denominator : ℝ) ≤ (numerator : ℝ) * (2 : ℝ) ^ k by exact_mod_cast shift)

theorem exp_neg_le_tail (k : ℕ) {z : ℝ} (large : (k : ℝ) ≤ z) :
    Real.exp (-z) ≤ tail k := by
  have expOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have powers := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) expOne k
  rw [← Real.exp_nat_mul] at powers
  have expK : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by simpa only [mul_one] using powers
  have lower := expK.trans (Real.exp_le_exp.mpr large)
  simpa only [tail, Real.exp_neg, one_div] using
    one_div_le_one_div_of_le (show (0 : ℝ) < (2 : ℝ) ^ k by positivity) lower

/-- Integer ceiling square root of a quotient, matching the runtime's
integer square root followed by one conditional increment. -/
def rootIndex (numerator denominator : ℕ) : ℕ :=
  let lower := Nat.sqrt (numerator / denominator)
  lower + if lower * lower * denominator < numerator then 1 else 0

theorem rootIndex_sound (numerator denominator : ℕ) (den_pos : 0 < denominator) :
    numerator ≤ rootIndex numerator denominator ^ 2 * denominator := by
  let lower := Nat.sqrt (numerator / denominator)
  have next : numerator / denominator < (lower + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have beyond : numerator < (lower + 1) ^ 2 * denominator :=
    (Nat.div_lt_iff_lt_mul den_pos).mp next
  change numerator ≤ (lower + (if lower * lower * denominator < numerator then 1 else 0)) ^ 2 * denominator
  by_cases needsRound : lower * lower * denominator < numerator
  · rw [if_pos needsRound]
    exact beyond.le
  · rw [if_neg needsRound, Nat.add_zero, pow_two]
    exact le_of_not_gt needsRound

def outwardRadius (numerator denominator bits : ℕ) : ℝ :=
  (rootIndex (numerator * (2 ^ bits) ^ 2) denominator : ℝ) / (2 : ℝ) ^ bits

theorem outwardRadius_nonnegative (numerator denominator bits : ℕ) :
    0 ≤ outwardRadius numerator denominator bits := by unfold outwardRadius; positivity

theorem outwardRadius_squared (numerator denominator bits : ℕ) (den_pos : 0 < denominator) :
    (numerator : ℝ) / (denominator : ℝ) ≤ outwardRadius numerator denominator bits ^ 2 := by
  have denR : 0 < (denominator : ℝ) := by exact_mod_cast den_pos
  rw [outwardRadius, div_pow]
  apply (div_le_div_iff₀ denR (by positivity)).2
  exact_mod_cast rootIndex_sound (numerator * (2 ^ bits) ^ 2) denominator den_pos

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

def squaredWidth (weight a b : ι → ℝ) : ℝ :=
  ∑ i, (weight i * (b i - a i)) ^ 2

def weightedStatistic (weight : ι → ℝ) (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, weight i * X i ω

def weightedTarget (μ : Measure Ω) (weight : ι → ℝ) (X : ι → Ω → ℝ) : ℝ :=
  ∑ i, weight i * ∫ ω, X i ω ∂μ

def gaussianParameter (weight a b : ι → ℝ) : ℝ≥0 :=
  ∑ i, (‖weight i * (b i - a i)‖₊ / 2) ^ 2

theorem gaussianParameter_eq (weight a b : ι → ℝ) :
    (gaussianParameter weight a b : ℝ) = squaredWidth weight a b / 4 := by
  rw [gaussianParameter, NNReal.coe_sum, squaredWidth, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs]
  rw [div_pow, sq_abs] <;> norm_num

/-- Nonidentically distributed paired effects may have different weights
and supports. Independence of the actual enrolled effects is explicit. -/
theorem weighted_centered_subgaussian (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (weight a b : ι → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (independent : iIndepFun X μ) (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) :
    HasSubgaussianMGF (fun ω => weightedStatistic weight X ω - weightedTarget μ weight X)
      (gaussianParameter weight a b) μ := by
  let weighted : ι → Ω → ℝ := fun i ω => weight i * X i ω
  let centered : ι → Ω → ℝ := fun i ω => weighted i ω - ∫ u, weighted i u ∂μ
  have centeredIndependent : iIndepFun centered μ := by
    exact independent.comp (fun i x => weight i * x - ∫ u, weighted i u ∂μ)
      (fun _ => (measurable_const.mul measurable_id).sub_const _)
  have component (i : ι) :
      HasSubgaussianMGF (centered i) ((‖weight i * (b i - a i)‖₊ / 2) ^ 2) μ := by
    have hm : AEMeasurable (weighted i) μ :=
      (measurable_const.mul measurable_id).comp_aemeasurable (measurable i)
    have hb : ∀ᵐ ω ∂μ, weighted i ω ∈ Set.Icc (weight i * a i) (weight i * b i) := by
      filter_upwards [bounded i] with ω h
      exact ⟨mul_le_mul_of_nonneg_left h.1 (nonnegative i),
        mul_le_mul_of_nonneg_left h.2 (nonnegative i)⟩
    simpa only [centered, mul_sub] using hasSubgaussianMGF_of_mem_Icc hm hb
  have total : HasSubgaussianMGF (fun ω => ∑ i, centered i ω) (gaussianParameter weight a b) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun centeredIndependent (fun i _ => component i)
  apply total.congr
  exact ae_of_all μ (fun ω => by
    simp only [centered, weighted, weightedStatistic, weightedTarget, Finset.sum_sub_distrib,
      integral_const_mul])

/-- For a nonnegative radius satisfying the exact squared-radius
inequality, the two tails consume at most twice the dyadic risk and the
single lower tail consumes at most one dyadic risk. At zero width the
strict tails are null, including when the radius is zero. -/
theorem dyadic_deviation_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (c : ℝ≥0) (width radius : ℝ) (k : ℕ)
    (subgaussian : HasSubgaussianMGF Y c μ) (parameter : (c : ℝ) = width / 4)
    (nonnegative : 0 ≤ width) (radius_nonnegative : 0 ≤ radius)
    (radius_squared : (k : ℝ) * width / 2 ≤ radius ^ 2) :
    μ.real {ω | radius < |Y ω|} ≤ 2 * tail k ∧ μ.real {ω | radius < -Y ω} ≤ tail k := by
  by_cases zeroWidth : width = 0
  · have coeZero : (c : ℝ) = 0 := by rw [parameter, zeroWidth, zero_div]
    have zeroC : c = 0 := NNReal.eq coeZero
    have law : HasSubgaussianMGF Y 0 μ := by simpa only [zeroC] using subgaussian
    have atZero := law.ae_eq_zero_of_hasSubgaussianMGF_zero
    have absNull : μ {ω | radius < |Y ω|} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [atZero] with ω zero
      change Y ω = 0 at zero
      intro contrary
      have fail : radius < |Y ω| := contrary
      rw [zero, abs_zero] at fail
      exact (not_lt_of_ge radius_nonnegative) fail
    have lowerNull : μ {ω | radius < -Y ω} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [atZero] with ω zero
      change Y ω = 0 at zero
      intro contrary
      have fail : radius < -Y ω := contrary
      rw [zero, neg_zero] at fail
      exact (not_lt_of_ge radius_nonnegative) fail
    constructor
    · simp only [measureReal_def, absNull, ENNReal.toReal_zero]
      unfold tail
      positivity
    · simp only [measureReal_def, lowerNull, ENNReal.toReal_zero]
      unfold tail
      positivity
  · have positive : 0 < width := lt_of_le_of_ne nonnegative (Ne.symm zeroWidth)
    have z : (k : ℝ) ≤ 2 * radius ^ 2 / width := by
      apply (le_div_iff₀ positive).2
      linarith only [radius_squared]
    have exponent : -radius ^ 2 / (2 * (c : ℝ)) = -(2 * radius ^ 2 / width) := by
      rw [parameter]
      field_simp [ne_of_gt positive] <;> ring
    have bound := exp_neg_le_tail k z
    constructor
    · have coarse := GeoLean.Analysis.absolute_tail μ Y c subgaussian radius radius_nonnegative
      have strict : {ω | radius < |Y ω|} ⊆ {ω | radius ≤ |Y ω|} :=
        fun ω h => (show radius < |Y ω| from h).le
      rw [exponent] at coarse
      exact (measureReal_mono strict).trans (coarse.trans (mul_le_mul_of_nonneg_left bound (by norm_num)))
    · have coarse : μ.real {ω | radius ≤ -Y ω} ≤ Real.exp (-radius ^ 2 / (2 * (c : ℝ))) := by
        simpa only [Pi.neg_apply] using subgaussian.neg.measure_ge_le radius_nonnegative
      have strict : {ω | radius < -Y ω} ⊆ {ω | radius ≤ -Y ω} :=
        fun ω h => (show radius < -Y ω from h).le
      rw [exponent] at coarse
      exact (measureReal_mono strict).trans (coarse.trans bound)

theorem weighted_dyadic_tails (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (weight a b : ι → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (independent : iIndepFun X μ) (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (radius powerRadius alpha beta : ℝ) (confidenceExponent powerExponent : ℕ)
    (radius_nonnegative : 0 ≤ radius) (power_nonnegative : 0 ≤ powerRadius)
    (radius_squared : (confidenceExponent : ℝ) * squaredWidth weight a b / 2 ≤ radius ^ 2)
    (power_squared : (powerExponent : ℝ) * squaredWidth weight a b / 2 ≤ powerRadius ^ 2)
    (confidenceRisk : tail confidenceExponent ≤ alpha / 2) (powerRisk : tail powerExponent ≤ beta) :
    μ.real {ω | radius < |weightedStatistic weight X ω - weightedTarget μ weight X|} ≤ alpha ∧
      μ.real {ω | powerRadius < weightedTarget μ weight X - weightedStatistic weight X ω} ≤ beta := by
  have law := weighted_centered_subgaussian μ X weight a b nonnegative independent measurable bounded
  have width_nonnegative : 0 ≤ squaredWidth weight a b :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (weight i * (b i - a i)))
  have parameter := gaussianParameter_eq weight a b
  have confidence := dyadic_deviation_bounds μ _ _ _ radius confidenceExponent law parameter
    width_nonnegative radius_nonnegative radius_squared
  have power := dyadic_deviation_bounds μ _ _ _ powerRadius powerExponent law parameter
    width_nonnegative power_nonnegative power_squared
  exact ⟨confidence.1.trans (by linarith only [confidenceRisk]),
    by simpa only [neg_sub] using power.2.trans powerRisk⟩

theorem weightedTarget_mem_range (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (weight a b : ι → ℝ) (nonnegative : ∀ i, 0 ≤ weight i)
    (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) :
    (∑ i, weight i * a i) ≤ weightedTarget μ weight X ∧
      weightedTarget μ weight X ≤ ∑ i, weight i * b i := by
  have bounds (i : ι) : a i ≤ (∫ ω, X i ω ∂μ) ∧ (∫ ω, X i ω ∂μ) ≤ b i := by
    have integrable := Integrable.of_mem_Icc (a i) (b i) (measurable i) (bounded i)
    constructor
    · have below := integral_mono_ae (integrable_const (a i)) integrable
        ((bounded i).mono fun _ h => h.1)
      simpa using below
    · have above := integral_mono_ae integrable (integrable_const (b i))
        ((bounded i).mono fun _ h => h.2)
      simpa using above
  constructor
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bounds i).1 (nonnegative i))
  · exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bounds i).2 (nonnegative i))

/-- A common per-unit measurement width also bounds the loss from using
the lower end of the weighted observation instead of its actual value. -/
theorem weighted_observation_lower (weight lower value upper : ι → ℝ) (maxWidth : ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (normalized : (∑ i, weight i) = 1)
    (enclosed : ∀ i, lower i ≤ value i ∧ value i ≤ upper i)
    (width : ∀ i, upper i - lower i ≤ maxWidth) :
    (∑ i, weight i * value i) - maxWidth ≤ ∑ i, weight i * lower i := by
  have gap : (∑ i, weight i * (value i - lower i)) ≤ ∑ i, weight i * maxWidth :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (enclosed i).2 _).trans (width i)) (nonnegative i))
  rw [← Finset.sum_mul, normalized, one_mul] at gap
  simp_rw [mul_sub, Finset.sum_sub_distrib] at gap
  linarith only [gap]

/-- Widen a pointwise observation enclosure by the certified radius and
intersect it with a separately justified population range. -/
theorem clipped_confidence (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y lower upper : Ω → ℝ) (target floor ceiling radius alpha : ℝ)
    (physical : floor ≤ target ∧ target ≤ ceiling)
    (enclosure : ∀ ω, lower ω ≤ Y ω ∧ Y ω ≤ upper ω)
    (tailBound : μ.real {ω | radius < |Y ω - target|} ≤ alpha) :
    μ.real {ω | ¬ (max floor (lower ω - radius) ≤ target ∧
      target ≤ min ceiling (upper ω + radius))} ≤ alpha := by
  have unclipped := GeoLean.Analysis.numerical_statistical_composition μ Y lower upper
    target radius alpha enclosure tailBound
  have inclusion : {ω | ¬ (max floor (lower ω - radius) ≤ target ∧
      target ≤ min ceiling (upper ω + radius))} ⊆
      {ω | ¬ (lower ω - radius ≤ target ∧ target ≤ upper ω + radius)} := by
    intro ω misses uncut
    exact misses ⟨max_le physical.1 uncut.1, le_min physical.2 uncut.2⟩
  exact (measureReal_mono inclusion).trans unclipped

/-- Failure to clear a strict prospective threshold under the declared
alternative entails a lower deviation beyond the prospective radius. -/
theorem prospective_failure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y lower : Ω → ℝ) (target margin gap radius powerRadius obsWidth beta : ℝ)
    (alternative : margin + gap ≤ target) (separated : radius + powerRadius + obsWidth < gap)
    (observation : ∀ ω, Y ω - obsWidth ≤ lower ω)
    (tailBound : μ.real {ω | powerRadius < target - Y ω} ≤ beta) :
    μ.real {ω | lower ω - radius ≤ margin} ≤ beta := by
  have inclusion : {ω | lower ω - radius ≤ margin} ⊆ {ω | powerRadius < target - Y ω} := by
    intro ω failed
    change lower ω - radius ≤ margin at failed
    change powerRadius < target - Y ω
    linarith only [alternative, separated, observation ω, failed]
  exact (measureReal_mono inclusion).trans tailBound

/-- Combine the confidence failure events under the unchanged sum of
the allocated contrast risks. No cross-contrast independence is used. -/
theorem simultaneous (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : ι → Set Ω)
    (risk : ι → ℝ) (familyRisk : ℝ)
    (bounds : ∀ i, μ.real (bad i) ≤ risk i) (allocation : (∑ i, risk i) ≤ familyRisk) :
    μ.real (⋃ i, bad i) ≤ familyRisk := by
  have bound := GeoLean.Statistics.Risk.finite_union μ bad risk (fun i => ⟨bounds i⟩)
  exact bound.bound.trans ((min_le_right _ _).trans allocation)

#print axioms outwardRadius_squared
#print axioms weighted_centered_subgaussian
#print axioms dyadic_deviation_bounds
#print axioms weighted_dyadic_tails
#print axioms weightedTarget_mem_range
#print axioms weighted_observation_lower
#print axioms clipped_confidence
#print axioms prospective_failure
#print axioms simultaneous

end

end GeoLean.Statistics.BoundedPairedDyadic
