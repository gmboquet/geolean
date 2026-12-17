import Mathlib

/-! Signed face residuals and the weighted variance used in discrete energy balances. -/

namespace GeoLean.Numerics.FaceEntropyBudget

theorem weighted_variance {ι : Type*} (s : Finset ι) (weight value : ι → ℝ)
    (total mean : ℝ) (ht : ∑ i ∈ s, weight i = total)
    (hm : ∑ i ∈ s, weight i * value i = total * mean) :
    (∑ i ∈ s, weight i * (value i - mean) ^ 2) =
      (∑ i ∈ s, weight i * value i ^ 2) - total * mean ^ 2 := by
  calc
    (∑ i ∈ s, weight i * (value i - mean) ^ 2) =
        ∑ i ∈ s, (weight i * value i ^ 2 - (weight i * value i) * (2 * mean)
          + weight i * mean ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (∑ i ∈ s, weight i * value i ^ 2) -
        (∑ i ∈ s, weight i * value i) * (2 * mean) + (∑ i ∈ s, weight i) * mean ^ 2 := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = _ := by rw [hm, ht]; ring

theorem weighted_square_nonincrease {ι : Type*} (s : Finset ι) (weight value : ι → ℝ)
    (total mean : ℝ) (hw : ∀ i ∈ s, 0 ≤ weight i)
    (ht : ∑ i ∈ s, weight i = total)
    (hm : ∑ i ∈ s, weight i * value i = total * mean) :
    total * mean ^ 2 ≤ ∑ i ∈ s, weight i * value i ^ 2 := by
  have nonnegative : 0 ≤ ∑ i ∈ s, weight i * (value i - mean) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  rw [weighted_variance s weight value total mean ht hm] at nonnegative
  exact sub_nonneg.mp nonnegative

/-- One common entropy flux has nonpositive defects on both sides exactly in the overlap. -/
theorem face_overlap {lower upper chosen : ℝ} :
    chosen - upper ≤ 0 ∧ lower - chosen ≤ 0 ↔ lower ≤ chosen ∧ chosen ≤ upper := by
  constructor
  · rintro ⟨hm, hp⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩

/-- The midpoint distributes a signed gap symmetrically, also when it is positive. -/
theorem midpoint_signed_defect (lower upper : ℝ) :
    (lower + upper) / 2 - upper = (lower - upper) / 2 ∧
      lower - (lower + upper) / 2 = (lower - upper) / 2 := by
  constructor <;> ring

theorem convexity_defect_bound {area before mixture endpoint outward : ℝ}
    (area_nonnegative : 0 ≤ area) (convex : endpoint ≤ mixture) :
    area * (endpoint - before) + outward ≤ area * (mixture - before) + outward := by
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right convex before) area_nonnegative) outward

/-- A stored quantity with affine head has exactly one linear work
term and one quadratic term under a held signed rate. -/
theorem affine_storage_work {g area z volume rate dt : ℝ} (positiveArea : 0 < area) :
    let after := volume + dt * rate
    g * after * (z + after / (2 * area)) - g * volume * (z + volume / (2 * area)) =
      dt * (g * rate * (z + volume / area)) + dt ^ 2 * (g * rate ^ 2 / (2 * area)) := by
  dsimp only
  field_simp [positiveArea.ne']
  <;> ring

/-- A held step within the linear-work cap cannot gain total energy
when mixing has a nonnegative dissipation. -/
theorem held_quadratic_step_nonincrease {dt linear quadratic mixing : ℝ}
    (nonnegativeTime : 0 ≤ dt) (cap : dt * quadratic ≤ linear) (dissipation : 0 ≤ mixing) :
    dt ^ 2 * quadratic - dt * linear - mixing ≤ 0 := by
  have held : dt ^ 2 * quadratic ≤ dt * linear := by
    simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left cap nonnegativeTime
  linarith

#print axioms affine_storage_work
#print axioms held_quadratic_step_nonincrease

end GeoLean.Numerics.FaceEntropyBudget
