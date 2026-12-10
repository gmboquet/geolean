import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.Moments.Covariance

/-!
# Moments of Poisson mixtures of finite random sums

The two factorial count moments follow directly from the Poisson PMF.
For each count, the mark moments give the conditional sum and mixed
product moments. The mixed moments are averaged with the exact count law.
-/

namespace GeoLean.Statistics.PoissonCompoundMoments

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Nat

noncomputable section

theorem shifted_weight (rate : ℝ≥0) (n : ℕ) :
    ((n : ℝ) + 1) * poissonPMFReal rate (n + 1) =
      (rate : ℝ) * poissonPMFReal rate n := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [poissonPMFReal, Nat.factorial_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
  field_simp [hn.ne', hf]

theorem first_factorial_moment (rate : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ) * poissonPMFReal rate n) (rate : ℝ) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * poissonPMFReal rate n
  have h : HasSum (fun n => f (n + 1)) (rate : ℝ) := by
    simpa only [f, Nat.cast_add, Nat.cast_one, shifted_weight, mul_one] using
      (poissonPMFRealSum rate).mul_left (rate : ℝ)
  have hr := (hasSum_nat_add_iff (f := f) (g := (rate : ℝ)) 1).1 h
  simpa only [f, Finset.sum_range_one, Nat.cast_zero, zero_mul, add_zero] using hr

theorem second_factorial_moment (rate : ℝ≥0) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * poissonPMFReal rate n) ((rate : ℝ) ^ 2) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1) * poissonPMFReal rate n
  have hshift (n : ℕ) : f (n + 2) = (rate : ℝ) ^ 2 * poissonPMFReal rate n := by
    have h1 := shifted_weight rate (n + 1)
    rw [Nat.cast_add, Nat.cast_one] at h1
    dsimp only [f]
    rw [show n + 2 = n + 1 + 1 from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    calc
      _ = ((n : ℝ) + 1) * (((n : ℝ) + 1 + 1) * poissonPMFReal rate (n + 1 + 1)) := by ring
      _ = (rate : ℝ) * (((n : ℝ) + 1) * poissonPMFReal rate (n + 1)) := by rw [h1]; ring
      _ = _ := by rw [shifted_weight]; ring
  have h : HasSum (fun n => f (n + 2)) ((rate : ℝ) ^ 2) := by
    simpa only [hshift, mul_one] using (poissonPMFRealSum rate).mul_left ((rate : ℝ) ^ 2)
  have hr := (hasSum_nat_add_iff (f := f) (g := (rate : ℝ) ^ 2) 2).1 h
  simpa [f, Finset.sum_range_succ] using hr

theorem conditional_sum_mean {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] (marks : I → Ω → ℝ) (mean : ℝ)
    (h : ∀ i, MemLp (marks i) 2 P) (hm : ∀ i, (∫ ω, marks i ω ∂P) = mean) :
    (∫ ω, ∑ i, marks i ω ∂P) = (Fintype.card I : ℝ) * mean := by
  rw [integral_finset_sum _ (fun i _ => (h i).integrable (by norm_num))]
  simp [hm]

/-- For a fixed count, different marks contribute the product of their
means, while the same mark contributes its mixed moment. -/
theorem conditional_mixed_product {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] (x y : I → Ω → ℝ) (mx my diagonal : ℝ)
    (hx : ∀ i, MemLp (x i) 2 P) (hy : ∀ i, MemLp (y i) 2 P)
    (hmx : ∀ i, (∫ ω, x i ω ∂P) = mx) (hmy : ∀ i, (∫ ω, y i ω ∂P) = my)
    (hd : ∀ i, (∫ ω, x i ω * y i ω ∂P) = diagonal)
    (hi : ∀ i j, i ≠ j → IndepFun (x i) (y j) P) :
    (∫ ω, (∑ i, x i ω) * (∑ j, y j ω) ∂P) =
      (Fintype.card I : ℝ) * diagonal +
        (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * (mx * my) := by
  classical
  have hsX : MemLp (fun ω => ∑ i, x i ω) 2 P := memLp_finset_sum _ fun i _ => hx i
  have hsY : MemLp (fun ω => ∑ i, y i ω) 2 P := memLp_finset_sum _ fun i _ => hy i
  have hdiag : ∀ i, covariance (x i) (y i) P = diagonal - mx * my := by
    intro i
    rw [covariance_eq_sub (hx i) (hy i)]
    simp only [Pi.mul_apply, hd, hmx, hmy]
  have hc := covariance_fun_sum_fun_sum hx hy
  have hsum (i : I) : (∑ j, covariance (x i) (y j) P) = diagonal - mx * my := by
    rw [Finset.sum_eq_single i (fun j _ hj => (hi i j hj.symm).covariance_eq_zero (hx i) (hy j))
      (by simp), hdiag]
  rw [covariance_eq_sub hsX hsY] at hc
  simp only [Pi.mul_apply, conditional_sum_mean x mx hx hmx, conditional_sum_mean y my hy hmy,
    hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
  rw [sub_eq_iff_eq_add] at hc
  rw [hc]
  ring

theorem mixture_mean (rate : ℝ≥0) (markMean : ℝ) :
    (∑' n : ℕ, poissonPMFReal rate n * ((n : ℝ) * markMean)) = (rate : ℝ) * markMean := by
  have h := (first_factorial_moment rate).mul_right markMean
  convert h.tsum_eq using 1
  congr 1
  funext n
  ring

theorem mixture_mixed_product (rate : ℝ≥0) (meanX meanY markProduct : ℝ) :
    (∑' n : ℕ, poissonPMFReal rate n *
      ((n : ℝ) * markProduct + (n : ℝ) * ((n : ℝ) - 1) * (meanX * meanY))) =
      (rate : ℝ) * markProduct + (rate : ℝ) ^ 2 * (meanX * meanY) := by
  have h := ((first_factorial_moment rate).mul_right markProduct).add
    ((second_factorial_moment rate).mul_right (meanX * meanY))
  convert h.tsum_eq using 1
  congr 1
  funext n
  ring

/-- After subtracting the product of the unconditional means, the
Poisson compound covariance is rate times the same-mark product moment. -/
theorem mixture_covariance (rate : ℝ≥0) (meanX meanY markProduct : ℝ) :
    (∑' n : ℕ, poissonPMFReal rate n *
      ((n : ℝ) * markProduct + (n : ℝ) * ((n : ℝ) - 1) * (meanX * meanY))) -
      (∑' n : ℕ, poissonPMFReal rate n * ((n : ℝ) * meanX)) *
        (∑' n : ℕ, poissonPMFReal rate n * ((n : ℝ) * meanY)) =
      (rate : ℝ) * markProduct := by
  rw [mixture_mixed_product, mixture_mean, mixture_mean]
  ring

end

end GeoLean.Statistics.PoissonCompoundMoments
