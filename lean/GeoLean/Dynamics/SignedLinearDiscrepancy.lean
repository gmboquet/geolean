import GeoLean.Dynamics.DissipativeDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Signed rational bounds for the survival and convolution factors of a
linearly draining balance. The variation-of-constants theorem supplies
the identity for any admitted continuous path satisfying the local
right-derivative balance and weighted forcing integrability.
-/

namespace GeoLean.Dynamics.SignedLinearDiscrepancy

open MeasureTheory

theorem survival {releaseLo releaseHi rate a b t : ℝ}
    (positive : 0 < releaseLo) (rateLower : releaseLo ≤ rate) (rateUpper : rate ≤ releaseHi)
    (nonnegative : 0 ≤ a) (atLower : a ≤ t) (atUpper : t ≤ b) :
    max 0 (1 - releaseHi * b) ≤ Real.exp (-(rate * t)) ∧
      Real.exp (-(rate * t)) ≤ 1 / (1 + releaseLo * a) := by
  have rateNonnegative : 0 ≤ rate := positive.le.trans rateLower
  have timeNonnegative : 0 ≤ t := nonnegative.trans atLower
  have lowerProduct : releaseLo * a ≤ rate * t :=
    mul_le_mul rateLower atLower nonnegative rateNonnegative
  have upperProduct : rate * t ≤ releaseHi * b :=
    mul_le_mul rateUpper atUpper timeNonnegative (rateNonnegative.trans rateUpper)
  constructor
  · exact max_le (Real.exp_pos _).le (by linarith only [Real.add_one_le_exp (-(rate * t)), upperProduct])
  · have tangent : 1 + releaseLo * a ≤ Real.exp (rate * t) := by
      linarith only [Real.add_one_le_exp (rate * t), lowerProduct]
    have denominator : 0 < 1 + releaseLo * a := by positivity
    simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le denominator tangent

theorem convolution_factor {releaseLo releaseHi rate a b t : ℝ}
    (positive : 0 < releaseLo) (rateLower : releaseLo ≤ rate) (rateUpper : rate ≤ releaseHi)
    (nonnegative : 0 ≤ a) (atLower : a ≤ t) (atUpper : t ≤ b) :
    max 0 (a * (1 - releaseHi * a / 2)) ≤ (∫ u in 0..t, Real.exp (-(rate * u))) ∧
      (∫ u in 0..t, Real.exp (-(rate * u))) ≤ min b (1 / releaseLo) := by
  let kernel := fun u : ℝ => Real.exp (-(rate * u))
  have ck : Continuous kernel := by dsimp only [kernel]; fun_prop
  have ct : Continuous (fun u : ℝ => 1 - releaseHi * u) := by fun_prop
  have timeNonnegative : 0 ≤ t := nonnegative.trans atLower
  have ratePositive : 0 < rate := positive.trans_le rateLower
  have kernelNonnegative (left right : ℝ) (order : left ≤ right) :
      0 ≤ ∫ u in left..right, kernel u :=
    intervalIntegral.integral_nonneg order (fun _ _ => (Real.exp_pos _).le)
  have tangent := intervalIntegral.integral_mono_on (μ := volume) nonnegative
      (ct.intervalIntegrable 0 a) (ck.intervalIntegrable 0 a) (fun u hu => by
        have cap := mul_le_mul_of_nonneg_right rateUpper hu.1
        dsimp only [kernel]
        linarith only [Real.add_one_le_exp (-(rate * u)), cap])
  have elementary : (∫ u in 0..a, 1 - releaseHi * u) = a * (1 - releaseHi * a / 2) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_const.mul continuous_id).intervalIntegrable 0 a)]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, smul_eq_mul, sub_zero, zero_pow two_ne_zero, mul_one]
    ring
  rw [elementary] at tangent
  have split := intervalIntegral.integral_add_adjacent_intervals
      (ck.intervalIntegrable 0 a) (ck.intervalIntegrable a t)
  change max 0 (a * (1 - releaseHi * a / 2)) ≤ (∫ u in 0..t, kernel u) ∧
      (∫ u in 0..t, kernel u) ≤ min b (1 / releaseLo)
  constructor
  · exact max_le (kernelNonnegative 0 t timeNonnegative)
      (by linarith only [tangent, split, kernelNonnegative a t atLower])
  · rcases eq_or_lt_of_le timeNonnegative with timeZero | timePositive
    · have bNonnegative := timeNonnegative.trans atUpper
      simp only [← timeZero, intervalIntegral.integral_same, le_min_iff]
      exact ⟨bNonnegative, (one_div_pos.mpr positive).le⟩
    have mean := GeoLean.Dynamics.DissipativeDecay.exponential_average rate 0 t ratePositive le_rfl timePositive
    have average : (∫ u in 0..t, kernel u) / t ≤ min 1 (1 / (rate * t)) := by
      simpa only [kernel, mul_zero, add_zero, sub_zero, div_one, one_mul] using mean
    refine le_min ?_ ?_
    · have bound := (div_le_iff₀ timePositive).mp (average.trans (min_le_left _ _))
      have upperTime : (∫ u in 0..t, kernel u) ≤ t := by simpa only [one_mul] using bound
      exact upperTime.trans atUpper
    · have bound := (div_le_iff₀ timePositive).mp (average.trans (min_le_right _ _))
      have cancel : (1 / (rate * t)) * t = 1 / rate := by
        field_simp [ratePositive.ne', timePositive.ne']
      exact (bound.trans_eq cancel).trans (one_div_le_one_div_of_le positive rateLower)

theorem signed_convolution {rate t lower upper : ℝ} (forcing : ℝ → ℝ)
    (nonnegative : 0 ≤ t)
    (integrable : IntervalIntegrable (fun s => Real.exp (-(rate * s)) * forcing s) volume 0 t)
    (bounds : ∀ s ∈ Set.Icc 0 t, lower ≤ forcing s ∧ forcing s ≤ upper) :
    lower * (∫ s in 0..t, Real.exp (-(rate * s))) ≤
        (∫ s in 0..t, Real.exp (-(rate * s)) * forcing s) ∧
      (∫ s in 0..t, Real.exp (-(rate * s)) * forcing s) ≤
        upper * (∫ s in 0..t, Real.exp (-(rate * s))) := by
  let kernel := fun s : ℝ => Real.exp (-(rate * s))
  have ck : Continuous kernel := by dsimp only [kernel]; fun_prop
  have lowerBound := intervalIntegral.integral_mono_on (μ := volume) nonnegative
      ((continuous_const.mul ck).intervalIntegrable 0 t) integrable (fun s hs => by
        rw [mul_comm lower]
        exact mul_le_mul_of_nonneg_left (bounds s hs).1 (Real.exp_pos _).le)
  have upperBound := intervalIntegral.integral_mono_on (μ := volume) nonnegative
      integrable ((continuous_const.mul ck).intervalIntegrable 0 t) (fun s hs => by
        rw [mul_comm upper]
        exact mul_le_mul_of_nonneg_left (bounds s hs).2 (Real.exp_pos _).le)
  rw [intervalIntegral.integral_const_mul] at lowerBound upperBound
  exact ⟨lowerBound, upperBound⟩

/-- Interval multiplication for a nonnegative weight and a signed discrepancy.
The displayed bounds use only the two active corners on each side. -/
theorem nonnegative_weight_product_bound
    {weightLower weightUpper weight valueLower valueUpper value : ℝ}
    (weightNonnegative : 0 ≤ weightLower)
    (weightFloor : weightLower ≤ weight) (weightCeiling : weight ≤ weightUpper)
    (valueFloor : valueLower ≤ value) (valueCeiling : value ≤ valueUpper) :
    min (weightLower * valueLower) (weightUpper * valueLower) ≤ weight * value ∧
      weight * value ≤ max (weightLower * valueUpper) (weightUpper * valueUpper) := by
  have nonnegative := weightNonnegative.trans weightFloor
  constructor
  · have endpoint := mul_le_mul_of_nonneg_left valueFloor nonnegative
    rcases le_total 0 valueLower with lowerNonnegative | lowerNonpositive
    · exact (min_le_left _ _).trans
        ((mul_le_mul_of_nonneg_right weightFloor lowerNonnegative).trans endpoint)
    · exact (min_le_right _ _).trans
        ((mul_le_mul_of_nonpos_right weightCeiling lowerNonpositive).trans endpoint)
  · have endpoint := mul_le_mul_of_nonneg_left valueCeiling nonnegative
    rcases le_total 0 valueUpper with upperNonnegative | upperNonpositive
    · exact endpoint.trans
        ((mul_le_mul_of_nonneg_right weightCeiling upperNonnegative).trans (le_max_right _ _))
    · exact endpoint.trans
        ((mul_le_mul_of_nonpos_right weightFloor upperNonpositive).trans (le_max_left _ _))

/-- The integrating factor is anchored at the requested endpoint. Piecewise
supports can share endpoint values even when their one-sided rates differ.
The theorem assumes an existing path and a constant rate on this support. -/
theorem variation_of_constants
    (error forcing : ℝ → ℝ) (rate start finish initial : ℝ)
    (ordered : start ≤ finish)
    (opening : error start = initial)
    (continuousError : ContinuousOn error (Set.Icc start finish))
    (balance : ∀ s ∈ Set.Ioo start finish,
      HasDerivWithinAt error (forcing s - rate * error s) (Set.Ioi s) s)
    (integrable : IntervalIntegrable
      (fun s => Real.exp (-(rate * (finish - s))) * forcing s) volume start finish) :
    error finish = Real.exp (-(rate * (finish - start))) * initial +
      ∫ s in start..finish, Real.exp (-(rate * (finish - s))) * forcing s := by
  let weight := fun s : ℝ => Real.exp (rate * (s - finish))
  have kernelEq (s : ℝ) : rate * (s - finish) = -(rate * (finish - s)) := by ring
  have continuousWeight : Continuous weight := by
    dsimp only [weight]
    fun_prop
  have weightDerivative (s : ℝ) : HasDerivAt weight (weight s * rate) s := by
    simpa only [weight, id_eq, mul_one] using
      (((hasDerivAt_id s).sub_const finish).const_mul rate).exp
  have transformedDerivative (s : ℝ) (hs : s ∈ Set.Ioo start finish) :
      HasDerivWithinAt (fun u => weight u * error u) (weight s * forcing s) (Set.Ioi s) s := by
    convert (weightDerivative s).hasDerivWithinAt.mul (balance s hs) using 1 <;> ring
  have integral := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ordered
    (continuousWeight.continuousOn.mul continuousError) transformedDerivative
      (show IntervalIntegrable (fun s => weight s * forcing s) volume start finish from
        by simpa only [weight, kernelEq] using integrable)
  have atFinish : weight finish = 1 := by simp [weight]
  rw [atFinish, one_mul, opening] at integral
  calc
    error finish = weight start * initial + ∫ s in start..finish, weight s * forcing s := by
      linarith only [integral]
    _ = _ := by simp only [weight, kernelEq]

/-- Reflect the chronological forcing integral into elapsed lag. The same
reflection preserves integrability for the signed convolution bound. -/
theorem lag_weighted_forcing (forcing : ℝ → ℝ) (rate start finish : ℝ)
    (integrable : IntervalIntegrable
      (fun s => Real.exp (-(rate * (finish - s))) * forcing s) volume start finish) :
    IntervalIntegrable (fun lag => Real.exp (-(rate * lag)) * forcing (finish - lag))
      volume 0 (finish - start) ∧
      (∫ s in start..finish, Real.exp (-(rate * (finish - s))) * forcing s) =
        ∫ lag in 0..finish - start, Real.exp (-(rate * lag)) * forcing (finish - lag) := by
  let weighted := fun s : ℝ => Real.exp (-(rate * (finish - s))) * forcing s
  have reflect (s : ℝ) : finish - (finish - s) = s := by ring
  constructor
  · simpa only [weighted, sub_self, reflect] using (integrable.comp_sub_left finish).symm
  · symm
    have shifted := intervalIntegral.integral_comp_sub_left weighted
      (a := (0 : ℝ)) (b := finish - start) finish
    simpa only [weighted, reflect, sub_zero] using shifted

/-- Subtract two admitted scalar balances and recover the signed convolution
with the same physical-minus-candidate convention as the opening error. The
source terms may vary in time within one held rate interval. -/
theorem paired_variation_of_constants
    (physical candidate physicalSource candidateSource : ℝ → ℝ)
    (rate start finish initialError : ℝ)
    (ordered : start ≤ finish)
    (opening : physical start - candidate start = initialError)
    (physicalContinuous : ContinuousOn physical (Set.Icc start finish))
    (candidateContinuous : ContinuousOn candidate (Set.Icc start finish))
    (physicalBalance : ∀ s ∈ Set.Ioo start finish,
      HasDerivWithinAt physical (physicalSource s - rate * physical s) (Set.Ioi s) s)
    (candidateBalance : ∀ s ∈ Set.Ioo start finish,
      HasDerivWithinAt candidate (candidateSource s - rate * candidate s) (Set.Ioi s) s)
    (integrable : IntervalIntegrable
      (fun s => Real.exp (-(rate * (finish - s))) * (physicalSource s - candidateSource s))
      volume start finish) :
    physical finish - candidate finish = Real.exp (-(rate * (finish - start))) * initialError +
      ∫ lag in 0..finish - start,
        Real.exp (-(rate * lag)) * (physicalSource (finish - lag) - candidateSource (finish - lag)) := by
  let forcing := fun s => physicalSource s - candidateSource s
  have discrepancyBalance (s : ℝ) (hs : s ∈ Set.Ioo start finish) :
      HasDerivWithinAt (fun u => physical u - candidate u)
        (forcing s - rate * (physical s - candidate s)) (Set.Ioi s) s := by
    convert (physicalBalance s hs).sub (candidateBalance s hs) using 1 <;> (dsimp only [forcing]; ring)
  have exactBalance := variation_of_constants (fun u => physical u - candidate u) forcing
    rate start finish initialError ordered opening (physicalContinuous.sub candidateContinuous)
    discrepancyBalance integrable
  rw [(lag_weighted_forcing forcing rate start finish integrable).2] at exactBalance
  exact exactBalance

end GeoLean.Dynamics.SignedLinearDiscrepancy
