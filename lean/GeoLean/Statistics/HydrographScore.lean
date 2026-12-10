import GeoLean.Statistics.ForecastEfficiency

/-!
# Absolute-power and relative-error hydrograph scores

All quantities use paired indices. The relative squared error scales each
residual by its own observed value. Reference spread and potential error
in the denominators use the common observed mean as the relative scale.
-/

namespace GeoLean.Statistics.HydrographScore

open ForecastEfficiency
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable def absoluteError (power : ℕ) (sim obs : Index → ℝ) : ℝ :=
  ∑ i, |obs i - sim i| ^ power

noncomputable def baselineError (power : ℕ) (obs : Index → ℝ) : ℝ :=
  absoluteError power (fun _ => mean obs) obs

noncomputable def potentialError (power : ℕ) (sim obs : Index → ℝ) : ℝ :=
  ∑ i, (|sim i - mean obs| + |obs i - mean obs|) ^ power

noncomputable def efficiency (power : ℕ) (sim obs : Index → ℝ) : ℝ :=
  1 - absoluteError power sim obs / baselineError power obs

noncomputable def agreement (power : ℕ) (sim obs : Index → ℝ) : ℝ :=
  1 - absoluteError power sim obs / potentialError power sim obs

noncomputable def relativeError (sim obs : Index → ℝ) : ℝ :=
  ∑ i, ((obs i - sim i) / obs i) ^ 2

noncomputable def relativeEfficiency (sim obs : Index → ℝ) : ℝ :=
  1 - relativeError sim obs / (baselineError 2 obs / mean obs ^ 2)

noncomputable def relativeAgreement (sim obs : Index → ℝ) : ℝ :=
  1 - relativeError sim obs / (potentialError 2 sim obs / mean obs ^ 2)

theorem efficiency_two_eq_nse [Nonempty Index] (sim obs : Index → ℝ) :
    efficiency 2 sim obs = nse sim obs := by
  have hcard : (Fintype.card Index : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hreverse (i : Index) : (obs i - sim i) ^ 2 = (sim i - obs i) ^ 2 := by ring
  simp only [efficiency, absoluteError, baselineError, sq_abs, hreverse, nse, variance, mse,
    Fintype.expect_eq_sum_div_card, div_div_div_cancel_right₀ hcard]

theorem agreement_between_zero_and_one (power : ℕ) (sim obs : Index → ℝ)
    (hpotential : 0 < potentialError power sim obs) :
    0 ≤ agreement power sim obs ∧ agreement power sim obs ≤ 1 := by
  have hnonneg : 0 ≤ absoluteError power sim obs := Finset.sum_nonneg (fun _ _ => by positivity)
  have hbound : absoluteError power sim obs ≤ potentialError power sim obs := by
    apply Finset.sum_le_sum
    intro i _
    have hp := abs_sub_le (obs i) (mean obs) (sim i)
    rw [abs_sub_comm (mean obs) (sim i), add_comm] at hp
    exact pow_le_pow_left₀ (abs_nonneg _) hp _
  exact ⟨sub_nonneg.2 ((div_le_one hpotential).2 hbound),
    sub_le_self _ (div_nonneg hnonneg hpotential.le)⟩

theorem agreement_eq_one_iff (power : ℕ) (sim obs : Index → ℝ)
    (hp : power ≠ 0) (hpotential : 0 < potentialError power sim obs) :
    agreement power sim obs = 1 ↔ sim = obs := by
  rw [agreement, sub_eq_self, div_eq_zero_iff, or_iff_left hpotential.ne']
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
      show 0 ≤ |obs j - sim j| ^ power by positivity)).1 h i (Finset.mem_univ i)
    exact (sub_eq_zero.mp (abs_eq_zero.mp (pow_eq_zero hi))).symm
  · rintro rfl
    simp [absoluteError, hp]

theorem same_residual_larger_on_smaller_observation (difference lower upper : ℝ)
    (hd : difference ≠ 0) (hl : 0 < lower) (hu : lower < upper) :
    (difference / upper) ^ 2 < (difference / lower) ^ 2 := by
  rw [div_pow, div_pow]
  apply div_lt_div_of_pos_left (sq_pos_of_ne_zero hd) (sq_pos_of_pos hl)
  exact pow_lt_pow_left₀ hu hl.le (by decide)

/-- Prefix replacement can only remove nonnegative error terms when
the denominator is fixed by the observations. -/
theorem replace_more_indices_improves_efficiency (power : ℕ) (obs : Index → ℝ)
    (fixed₁ fixed₂ : Finset Index) (hinclude : fixed₁ ⊆ fixed₂)
    (hbase : 0 < baselineError power obs)
    [DecidableEq Index] :
    efficiency power (fun i => if i ∈ fixed₁ then obs i else mean obs) obs ≤
      efficiency power (fun i => if i ∈ fixed₂ then obs i else mean obs) obs := by
  unfold efficiency
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ hbase.le
  apply Finset.sum_le_sum
  intro i _
  by_cases h₂ : i ∈ fixed₂
  · by_cases h₁ : i ∈ fixed₁
    · simp [h₁, h₂]
    · simp only [h₁, h₂, if_pos, if_false, sub_self, abs_zero]
      cases power <;> simp
  · have h₁ : i ∉ fixed₁ := fun h => h₂ (hinclude h)
    simp [h₁, h₂]

end GeoLean.Statistics.HydrographScore
