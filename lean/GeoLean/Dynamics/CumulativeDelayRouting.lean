import GeoLean.Dynamics.CausalDiscreteConvolution

/-!
# Causal routing by cumulative delay fractions

A pulse enters at the start of its time step. Successive differences of the
cumulative delay fraction give its discharge weights. The finite-window
ledger retains water whose delay extends beyond the last included step.
The input array starts with no in-transit water from earlier pulses.
-/

namespace GeoLean.Dynamics.CumulativeDelayRouting

open Finset
open CausalDiscreteConvolution (causalConvolution)

/-- Future outlet slots contributed by pulses that arrived strictly earlier. -/
def queue {n : ℕ} (input : Fin n → ℝ) (weight : ℕ → ℝ) (time offset : ℕ) : ℝ :=
  ∑ j : Fin n, if j.val < time then input j * weight (time + offset - j.val) else 0

theorem queue_zero {n : ℕ} (input : Fin n → ℝ) (weight : ℕ → ℝ) (offset : ℕ) :
    queue input weight 0 offset = 0 := by simp [queue]

theorem outlet_eq_queue_add_current {n : ℕ} (input : Fin n → ℝ) (weight : ℕ → ℝ) (t : Fin n) :
    causalConvolution input weight t = queue input weight t.val 0 + input t * weight 0 := by
  have hs : (∑ j : Fin n, if j = t then input t * weight 0 else 0) = input t * weight 0 := by simp
  rw [← hs, queue, ← sum_add_distrib, causalConvolution]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j.val t.val with hj | hj | hj
  · simp [hj, hj.le, show j ≠ t from fun he => hj.ne (congrArg Fin.val he)]
  · have he : j = t := Fin.ext hj
    subst j
    simp
  · simp [not_le.mpr hj, hj.not_gt, show j ≠ t from fun he => hj.ne (congrArg Fin.val he).symm]

theorem queue_shift {n : ℕ} (input : Fin n → ℝ) (weight : ℕ → ℝ) (t : Fin n) (offset : ℕ) :
    queue input weight (t.val + 1) offset =
      queue input weight t.val (offset + 1) + input t * weight (offset + 1) := by
  have hs : (∑ j : Fin n, if j = t then input t * weight (offset + 1) else 0) =
      input t * weight (offset + 1) := by simp
  rw [← hs, queue, queue, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy j.val t.val with hj | hj | hj
  · simp [hj, show j.val < t.val + 1 by omega,
      show j ≠ t from fun he => hj.ne (congrArg Fin.val he),
      show t.val + 1 + offset = t.val + (offset + 1) by omega]
  · have he : j = t := Fin.ext hj
    subst j
    simp [show t.val + 1 + offset - t.val = offset + 1 by omega]
  · simp [show ¬ j.val < t.val + 1 by omega, hj.not_gt,
      show j ≠ t from fun he => hj.ne (congrArg Fin.val he).symm]

/-- The discharge weight for the interval from lag `j` to lag `j + 1`. -/
def binWeight (cdf : ℕ → ℝ) (j : ℕ) : ℝ := cdf (j + 1) - cdf j

theorem binWeight_nonneg {cdf : ℕ → ℝ} (h : Monotone cdf) (j : ℕ) :
    0 ≤ binWeight cdf j := sub_nonneg.mpr (h (Nat.le_succ j))

theorem sum_binWeight (cdf : ℕ → ℝ) (steps : ℕ) :
    ∑ j ∈ range steps, binWeight cdf j = cdf steps - cdf 0 := by
  exact sum_range_sub cdf steps

/-- Release by the boundary at the end of `steps` complete time intervals. -/
def released {n : ℕ} (input : Fin n → ℝ) (cdf : ℕ → ℝ) (steps : ℕ) : ℝ :=
  ∑ j : Fin n, input j * cdf (steps - j.val)

/-- Water in transit from pulses that entered strictly before this boundary. -/
def pending {n : ℕ} (input : Fin n → ℝ) (cdf : ℕ → ℝ) (steps : ℕ) : ℝ :=
  ∑ j : Fin n, if j.val < steps then input j * (1 - cdf (steps - j.val)) else 0

theorem released_zero {n : ℕ} (input : Fin n → ℝ) (cdf : ℕ → ℝ) (h₀ : cdf 0 = 0) :
    released input cdf 0 = 0 := by
  simp [released, h₀]

theorem release_increment_eq_convolution {n : ℕ} (input : Fin n → ℝ) (cdf : ℕ → ℝ)
    (t : Fin n) :
    released input cdf (t.val + 1) - released input cdf t.val =
      causalConvolution input (binWeight cdf) t := by
  rw [released, released, ← sum_sub_distrib, causalConvolution]
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val ≤ t.val
  · rw [if_pos hj, binWeight, show t.val + 1 - j.val = t.val - j.val + 1 by omega, mul_sub]
  · rw [if_neg hj, show t.val + 1 - j.val = 0 by omega, show t.val - j.val = 0 by omega]
    exact sub_self _

theorem released_add_pending {n : ℕ} (input : Fin n → ℝ) (cdf : ℕ → ℝ)
    (h₀ : cdf 0 = 0) (steps : ℕ) :
    released input cdf steps + pending input cdf steps =
      ∑ j : Fin n, if j.val < steps then input j else 0 := by
  rw [released, pending, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hj : j.val < steps
  · simp [hj, mul_sub]
  · simp [hj, show steps - j.val = 0 by omega, h₀]

theorem pending_nonneg {n : ℕ} (input : Fin n → ℝ) (cdf : ℕ → ℝ)
    (hi : ∀ j, 0 ≤ input j) (hc : ∀ j, cdf j ≤ 1) (steps : ℕ) :
    0 ≤ pending input cdf steps := by
  apply sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (hi j) (sub_nonneg.mpr (hc _))
  · rfl

theorem total_outlet_add_pending {n : ℕ} (input : Fin n → ℝ) (cdf : ℕ → ℝ)
    (h₀ : cdf 0 = 0) :
    (∑ t : Fin n, causalConvolution input (binWeight cdf) t) + pending input cdf n =
      ∑ t : Fin n, input t := by
  simp_rw [← release_increment_eq_convolution input cdf]
  rw [Fin.sum_univ_eq_sum_range (fun t => released input cdf (t + 1) - released input cdf t),
    sum_range_sub, released_zero input cdf h₀, sub_zero, released_add_pending input cdf h₀]
  simp only [Fin.is_lt, if_true]

/-- Conditional cumulative distribution of a pulse given release by the cutoff. -/
noncomputable def normalizedCutoff (cdf : ℕ → ℝ) (cutoff : ℕ) (j : ℕ) : ℝ :=
  cdf (min j cutoff) / cdf cutoff

theorem normalizedCutoff_zero (cdf : ℕ → ℝ) (cutoff : ℕ) (h₀ : cdf 0 = 0) :
    normalizedCutoff cdf cutoff 0 = 0 := by simp [normalizedCutoff, h₀]

theorem normalizedCutoff_at_cutoff (cdf : ℕ → ℝ) (cutoff : ℕ) (h : 0 < cdf cutoff) :
    normalizedCutoff cdf cutoff cutoff = 1 := by simp [normalizedCutoff, h.ne']

theorem normalizedCutoff_mono {cdf : ℕ → ℝ} {cutoff : ℕ} (h : Monotone cdf)
    (hp : 0 ≤ cdf cutoff) : Monotone (normalizedCutoff cdf cutoff) :=
  fun _ _ hle => div_le_div_of_nonneg_right (h (min_le_min_right cutoff hle)) hp

theorem normalizedCutoff_bins_sum (cdf : ℕ → ℝ) (cutoff : ℕ)
    (h₀ : cdf 0 = 0) (hp : 0 < cdf cutoff) :
    ∑ j ∈ range cutoff, binWeight (normalizedCutoff cdf cutoff) j = 1 := by
  rw [sum_binWeight, normalizedCutoff_at_cutoff cdf cutoff hp,
    normalizedCutoff_zero cdf cutoff h₀, sub_zero]

theorem normalizedCutoff_binWeight (cdf : ℕ → ℝ) (cutoff j : ℕ) :
    binWeight (normalizedCutoff cdf cutoff) j =
      if j < cutoff then binWeight cdf j / cdf cutoff else 0 := by
  unfold binWeight normalizedCutoff
  split_ifs with hj
  · rw [min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le, sub_div]
  · rw [min_eq_right (by omega), min_eq_right (by omega), sub_self]

/-- Clipping a noisy cumulative difference at zero does not increase its
absolute error with respect to a nonnegative exact bin weight. -/
theorem clamped_bin_error (left right computedLeft computedRight : ℝ) (h : left ≤ right) :
    |max 0 (computedRight - computedLeft) - (right - left)| ≤
      |computedRight - right| + |computedLeft - left| := by
  have he : |(computedRight - computedLeft) - (right - left)| ≤
      |computedRight - right| + |computedLeft - left| := by
    rw [show (computedRight - computedLeft) - (right - left) =
      (computedRight - right) - (computedLeft - left) by ring]
    exact abs_sub _ _
  apply le_trans _ he
  by_cases hh : 0 ≤ computedRight - computedLeft
  · rw [max_eq_right hh]
  · have hd : computedRight - computedLeft ≤ 0 := le_of_not_ge hh
    rw [max_eq_left hd, abs_of_nonpos (by linarith : 0 - (right - left) ≤ 0),
      abs_of_nonpos (by linarith : (computedRight - computedLeft) - (right - left) ≤ 0)]
    linarith

/-- Difference between the full and the renormalized finite delay fractions.
This bounds the cumulative outlet error of a single unit pulse. -/
theorem normalizedCutoff_abs_sub_le {cdf : ℕ → ℝ} {cutoff : ℕ} (h : Monotone cdf)
    (h₀ : cdf 0 = 0) (hp : 0 < cdf cutoff) (h₁ : ∀ j, cdf j ≤ 1) (j : ℕ) :
    |normalizedCutoff cdf cutoff j - cdf j| ≤ 1 - cdf cutoff := by
  by_cases hj : j ≤ cutoff
  · rw [normalizedCutoff, min_eq_left hj]
    have ha : 0 ≤ cdf j := by simpa [h₀] using h (Nat.zero_le j)
    have hb := h hj
    have he : cdf j / cdf cutoff - cdf j = (cdf j / cdf cutoff) * (1 - cdf cutoff) := by
      field_simp [hp.ne']
    rw [he, abs_of_nonneg (mul_nonneg (div_nonneg ha hp.le) (sub_nonneg.mpr (h₁ cutoff)))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (h₁ cutoff)) ((div_le_one hp).2 hb)
  · rw [normalizedCutoff, min_eq_right (le_of_not_ge hj), div_self hp.ne',
      abs_of_nonneg (sub_nonneg.mpr (h₁ j))]
    exact sub_le_sub_left (h (le_of_not_ge hj)) 1

theorem released_normalizedCutoff_error {n : ℕ} (input : Fin n → ℝ) (cdf : ℕ → ℝ)
    (cutoff steps : ℕ) (h : Monotone cdf) (h₀ : cdf 0 = 0) (hp : 0 < cdf cutoff)
    (h₁ : ∀ j, cdf j ≤ 1) :
    |released input (normalizedCutoff cdf cutoff) steps - released input cdf steps| ≤
      (∑ j : Fin n, |input j|) * (1 - cdf cutoff) := by
  rw [released, released, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (normalizedCutoff_abs_sub_le h h₀ hp h₁ _) (abs_nonneg _)

end GeoLean.Dynamics.CumulativeDelayRouting
