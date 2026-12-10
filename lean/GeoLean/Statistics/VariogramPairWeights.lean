import GeoLean.Statistics.VariogramScore

/-!
# Normalization of symmetric variogram pair weights

With symmetric weights and positive order, a full ordered sum is twice
the sum that counts each distinct pair once. Halving the weights in
the full sum makes the scores equal for each forecast and observation.
-/

namespace GeoLean.Statistics.VariogramPairWeights

open MeasureTheory VariogramScore
open scoped BigOperators

noncomputable section

variable {Site : Type*} [Fintype Site] [LinearOrder Site]

theorem symmetric_pair_sum (term : Site × Site → ℝ)
    (hs : ∀ i j, term (i, j) = term (j, i)) (hz : ∀ i, term (i, i) = 0) :
    (∑ ij, term ij) = 2 * ∑ ij ∈ Finset.univ.filter (fun ij : Site × Site => ij.1 < ij.2),
      term ij := by
  let upper := Finset.univ.filter (fun ij : Site × Site => ij.1 < ij.2)
  let lower := Finset.univ.filter (fun ij : Site × Site => ij.2 < ij.1)
  have hsplit : (∑ ij, term ij) = (∑ ij ∈ upper, term ij) + ∑ ij ∈ lower, term ij := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun ij : Site × Site => ij.1 < ij.2)]
    congr 1
    apply (Finset.sum_subset ?_ ?_).symm
    · intro ij hi
      have h : ij.2 < ij.1 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt_of_gt h⟩
    · rintro ⟨i, j⟩ hij hn
      have h₁ : ¬i < j := (Finset.mem_filter.mp hij).2
      have h₂ : ¬j < i := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have heq : i = j := le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
      rw [← heq, hz]
  have hswap : (∑ ij ∈ lower, term ij) = ∑ ij ∈ upper, term ij := by
    apply Finset.sum_equiv (Equiv.prodComm Site Site)
    · intro ij
      simp [upper, lower]
    · rintro ⟨i, j⟩ _
      exact hs i j
  rw [hsplit, hswap, two_mul]

theorem score_ordered_eq_twice_unordered (p : ℝ) (hp : 0 < p) (weight : Site × Site → ℝ)
    (hw : ∀ i j, weight (i, j) = weight (j, i)) (P : Measure (Site → ℝ)) (y : Site → ℝ) :
    score p weight P y =
      2 * ∑ ij ∈ Finset.univ.filter (fun ij : Site × Site => ij.1 < ij.2),
        weight ij * (differencePower p ij y - 2 * variogram p P ij)^2 := by
  rw [score_eq_pair_sum]
  apply symmetric_pair_sum
  · intro i j
    have h (x : Site → ℝ) : differencePower p (i, j) x = differencePower p (j, i) x := by
      simp only [differencePower, abs_sub_comm (x i) (x j)]
    simp_rw [hw i j, variogram, h]
  · intro i
    simp [differencePower, variogram, Real.zero_rpow hp.ne']

theorem score_half_weights_eq_unordered (p : ℝ) (hp : 0 < p) (weight : Site × Site → ℝ)
    (hw : ∀ i j, weight (i, j) = weight (j, i)) (P : Measure (Site → ℝ)) (y : Site → ℝ) :
    score p (fun ij => weight ij / 2) P y =
      ∑ ij ∈ Finset.univ.filter (fun ij : Site × Site => ij.1 < ij.2),
        weight ij * (differencePower p ij y - 2 * variogram p P ij)^2 := by
  rw [score_ordered_eq_twice_unordered p hp _ (fun i j => congrArg (fun w => w / 2) (hw i j)),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun ij _ => by ring

end

end GeoLean.Statistics.VariogramPairWeights
