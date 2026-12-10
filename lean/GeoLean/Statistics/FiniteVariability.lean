import GeoLean.Statistics.ForecastEfficiency

/-!
# Variation of finite paired records

A time-varying reference changes variance through its own variance and
its covariance with the sample. The population and sample divisors
produce the same units with different finite-sample values.
-/

namespace GeoLean.Statistics.FiniteVariability

open GeoLean.Statistics.ForecastEfficiency
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

theorem variance_sub (samples reference : Index → ℝ) :
    variance (fun i => samples i - reference i) =
      variance samples + variance reference - 2 * covariance samples reference := by
  have hm : mean (fun i => samples i - reference i) = mean samples - mean reference :=
    Finset.expect_sub_distrib _ _ _
  calc
    _ = 𝔼 i, ((samples i - mean samples)^2 + (reference i - mean reference)^2 -
        2 * ((samples i - mean samples) * (reference i - mean reference))) := by
      unfold variance
      rw [hm]
      apply Finset.expect_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [variance, covariance, Finset.expect_add_distrib, Finset.expect_sub_distrib,
        ← Finset.mul_expect]

theorem variance_sub_constant [Nonempty Index] (samples : Index → ℝ) (reference : ℝ) :
    variance (fun i => samples i - reference) = variance samples := by
  have hc : covariance samples (fun _ => reference) = 0 := by
    unfold covariance
    rw [mean_constant]
    simp
  exact (variance_sub samples (fun _ => reference)).trans (by
    rw [hc, variance_constant, mul_zero, add_zero, sub_zero])

theorem variance_nonnegative (samples : Index → ℝ) : 0 ≤ variance samples := by
  unfold variance
  apply Finset.expect_nonneg
  intro i _
  positivity

noncomputable def sampleVariance (samples : Index → ℝ) : ℝ :=
  (∑ i, (samples i - mean samples)^2) / ((Fintype.card Index : ℝ) - 1)

noncomputable def sampleStandardDeviation (samples : Index → ℝ) : ℝ :=
  Real.sqrt (sampleVariance samples)

theorem sampleVariance_eq_scale_mul_variance [Nonempty Index] (samples : Index → ℝ) :
    sampleVariance samples =
      ((Fintype.card Index : ℝ) / ((Fintype.card Index : ℝ) - 1)) * variance samples := by
  have hn : (Fintype.card Index : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold sampleVariance variance
  rw [Fintype.expect_eq_sum_div_card]
  rw [div_mul_div_comm, mul_comm (Fintype.card Index : ℝ)]
  exact (mul_div_mul_right _ _ hn).symm

theorem sample_deviation_eq_scale_mul_population (samples : Index → ℝ)
    (hn : 1 < Fintype.card Index) :
    sampleStandardDeviation samples =
      Real.sqrt ((Fintype.card Index : ℝ) / ((Fintype.card Index : ℝ) - 1)) *
        standardDeviation samples := by
  have hnonempty : Nonempty Index := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hn)
  have hcard : 1 < (Fintype.card Index : ℝ) := by exact_mod_cast hn
  have hscale : 0 ≤ (Fintype.card Index : ℝ) / ((Fintype.card Index : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hcard.le)
  unfold sampleStandardDeviation standardDeviation
  rw [sampleVariance_eq_scale_mul_variance, Real.sqrt_mul hscale]

#print axioms variance_sub
#print axioms variance_sub_constant
#print axioms variance_nonnegative
#print axioms sampleVariance_eq_scale_mul_variance
#print axioms sample_deviation_eq_scale_mul_population

end GeoLean.Statistics.FiniteVariability
