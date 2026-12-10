import Mathlib.Tactic

/-!
# Integer subcycling below a strict timestep limit

A positive outer timestep is split into equal inner steps. The largest
admissible inner step uses the fewest positive integer subdivisions below
the supplied strict limit.
-/

namespace GeoLean.Numerics.IntegerSubcycling

noncomputable def substepCount (outerStep limit : ℝ) : ℕ :=
  ⌊outerStep / limit⌋₊ + 1

/-- For a positive integer count, the strict cap is satisfied exactly when
the count is at least the floor-plus-one selector. The extra subdivision
is necessary when the outer-step-to-limit ratio is integral. -/
theorem admissible_iff_count_le
    {outerStep limit : ℝ} (houter : 0 < outerStep) (hlimit : 0 < limit)
    {count : ℕ} (hcount : 0 < count) :
    outerStep / (count : ℝ) < limit ↔ substepCount outerStep limit ≤ count := by
  have hcountReal : 0 < (count : ℝ) := by exact_mod_cast hcount
  rw [div_lt_iff₀ hcountReal, mul_comm limit (count : ℝ), ← div_lt_iff₀ hlimit,
    ← Nat.floor_lt (div_nonneg houter.le hlimit.le)]
  exact Nat.succ_le_iff.symm

/-- The selected step satisfies the strict cap, lands exactly on the outer
step, and is maximal among all feasible positive integer subdivisions. -/
theorem largest_substep
    {outerStep limit : ℝ} (houter : 0 < outerStep) (hlimit : 0 < limit) :
    let count := substepCount outerStep limit
    0 < count ∧ outerStep / (count : ℝ) < limit ∧
      (count : ℝ) * (outerStep / (count : ℝ)) = outerStep ∧
      ∀ candidate : ℕ, 0 < candidate → outerStep / (candidate : ℝ) < limit →
        outerStep / (candidate : ℝ) ≤ outerStep / (count : ℝ) := by
  let count := substepCount outerStep limit
  have hcount : 0 < count := Nat.zero_lt_succ _
  have hcountReal : 0 < (count : ℝ) := by exact_mod_cast hcount
  refine ⟨hcount, (admissible_iff_count_le houter hlimit hcount).2 le_rfl, ?_, ?_⟩
  · change (count : ℝ) * (outerStep / (count : ℝ)) = outerStep
    calc
      _ = (count : ℝ) * (count : ℝ)⁻¹ * outerStep := by ring
      _ = outerStep := by rw [mul_inv_cancel₀ hcountReal.ne', one_mul]
  · intro candidate hcandidate hcap
    have hcandidateReal : 0 < (candidate : ℝ) := by exact_mod_cast hcandidate
    have hminimal : count ≤ candidate := (admissible_iff_count_le houter hlimit hcandidate).1 hcap
    exact (div_le_div_iff_of_pos_left houter hcandidateReal hcountReal).2 (by exact_mod_cast hminimal)

#print axioms admissible_iff_count_le
#print axioms largest_substep

end GeoLean.Numerics.IntegerSubcycling
