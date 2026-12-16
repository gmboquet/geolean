import GeoLean.Dynamics.DissipativeDecay

/-!
Signed rational bounds for the survival and convolution factors of a
linearly draining balance. The use of these inequalities for a particular
model assumes the variation-of-constants identity for its paired paths.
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

end GeoLean.Dynamics.SignedLinearDiscrepancy
