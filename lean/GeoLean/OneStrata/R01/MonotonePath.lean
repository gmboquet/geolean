import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Finite monotone section inference for OneStrata R01.

Age bins increase in Ma. A path from a lower to a higher horizon may stay
at its age or move to a younger bin. The mass at a selected horizon is the
product of its forward weight and the backward weight of later horizons.
-/
namespace GeoLean.OneStrata.R01.MonotonePath

open scoped BigOperators

variable {bins : ℕ}

abbrev Weights (bins : ℕ) := Fin bins → ℝ

noncomputable def atLeast (weight : Weights bins) (bin : Fin bins) : ℝ :=
  ∑ older ∈ Finset.univ.filter (bin ≤ ·), weight older

noncomputable def atMost (weight : Weights bins) (bin : Fin bins) : ℝ :=
  ∑ younger ∈ Finset.univ.filter (· ≤ bin), weight younger

/-- Extend the weighted prefix by one horizon. -/
noncomputable def forwardStep (previous horizon : Weights bins) : Weights bins :=
  fun bin => horizon bin * atLeast previous bin

/-- Extend the tail backward across one horizon. The current bin's own
likelihood is already in its forward weight. -/
noncomputable def backwardStep (horizon tail : Weights bins) : Weights bins :=
  fun bin => atMost (fun next => horizon next * tail next) bin

theorem cut_move (previous horizon tail : Weights bins) :
    (∑ bin, forwardStep previous horizon bin * tail bin) =
      ∑ bin, previous bin * backwardStep horizon tail bin := by
  unfold forwardStep backwardStep atLeast atMost
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro older _
  apply Finset.sum_congr rfl
  intro younger _
  by_cases ordered : younger ≤ older
  · simp [ordered, mul_assoc, mul_left_comm]
  · simp [ordered]

noncomputable def backwardTail : List (Weights bins) → Weights bins
  | [] => fun _ => 1
  | horizon :: tail => backwardStep horizon (backwardTail tail)

noncomputable def totalPathWeight (forwardMass : Weights bins)
    (remaining : List (Weights bins)) : ℝ :=
  ∑ bin, (remaining.foldl forwardStep forwardMass) bin

/-- The forward total equals the sum of masses from any prefix and its
matching suffix. In both calculations the head of `remaining` is the
first higher horizon. -/
theorem total_eq_cut (forwardMass : Weights bins) (remaining : List (Weights bins)) :
    totalPathWeight forwardMass remaining = ∑ bin, forwardMass bin * backwardTail remaining bin := by
  induction remaining generalizing forwardMass with
  | nil => simp [totalPathWeight, backwardTail]
  | cons horizon tail ih =>
      change totalPathWeight (forwardStep forwardMass horizon) tail = _
      rw [ih]
      exact cut_move forwardMass horizon (backwardTail tail)

noncomputable def massAt (forwardMass : Weights bins) (remaining : List (Weights bins))
    (selected : Fin bins) : ℝ :=
  totalPathWeight (fun bin => if bin = selected then forwardMass bin else 0) remaining

/-- Conditioning by retaining only the selected bin in the forward vector
gives the same unnormalized weight as the local forward/backward product. -/
theorem massAt_eq_product (forwardMass : Weights bins) (remaining : List (Weights bins))
    (selected : Fin bins) :
    massAt forwardMass remaining selected = forwardMass selected * backwardTail remaining selected := by
  rw [massAt, total_eq_cut]
  simp [ite_mul]

theorem sum_normalized_masses (forwardMass : Weights bins) (remaining : List (Weights bins))
    (positive : 0 < totalPathWeight forwardMass remaining) :
    (∑ bin, massAt forwardMass remaining bin / totalPathWeight forwardMass remaining) = 1 := by
  simp only [massAt_eq_product, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← total_eq_cut, mul_inv_cancel₀ (ne_of_gt positive)]

/-- Normalize an exact weight vector by its total mass. The caller needs
positive mass to interpret the result as a probability distribution. -/
noncomputable def normalizeWeights (weights : Weights bins) : Weights bins :=
  fun bin => weights bin / ∑ other, weights other

private noncomputable def scaleWeights (factor : ℝ) (weights : Weights bins) : Weights bins :=
  fun bin => factor * weights bin

private theorem normalizeWeights_scale (factor : ℝ) (weights : Weights bins)
    (nonzero : factor ≠ 0) :
    normalizeWeights (scaleWeights factor weights) = normalizeWeights weights := by
  funext bin
  simp only [normalizeWeights, scaleWeights, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ nonzero

private theorem normalizeWeights_eq_scale (weights : Weights bins) :
    normalizeWeights weights = scaleWeights (∑ bin, weights bin)⁻¹ weights := by
  funext bin
  simp [normalizeWeights, scaleWeights, div_eq_mul_inv, mul_comm]

/-- Per-horizon and prefix normalization leave the next normalized prefix
unchanged in exact arithmetic when both rescaling masses are nonzero. -/
theorem normalizeForwardStep_eq (previous horizon : Weights bins)
    (previous_mass : (∑ bin, previous bin) ≠ 0) (horizon_mass : (∑ bin, horizon bin) ≠ 0) :
    normalizeWeights (forwardStep (normalizeWeights previous) (normalizeWeights horizon)) =
      normalizeWeights (forwardStep previous horizon) := by
  rw [normalizeWeights_eq_scale previous, normalizeWeights_eq_scale horizon]
  have scaled (a b : ℝ) :
      forwardStep (scaleWeights a previous) (scaleWeights b horizon) =
        scaleWeights (a * b) (forwardStep previous horizon) := by
    funext bin
    simp only [forwardStep, atLeast, scaleWeights, ← Finset.mul_sum]
    ac_rfl
  rw [scaled, normalizeWeights_scale _ _
    (mul_ne_zero (inv_ne_zero previous_mass) (inv_ne_zero horizon_mass))]

/-- Per-horizon and tail normalization leave the next normalized tail
unchanged in exact arithmetic when both rescaling masses are nonzero. -/
theorem normalizeBackwardStep_eq (horizon tail : Weights bins)
    (horizon_mass : (∑ bin, horizon bin) ≠ 0) (tail_mass : (∑ bin, tail bin) ≠ 0) :
    normalizeWeights (backwardStep (normalizeWeights horizon) (normalizeWeights tail)) =
      normalizeWeights (backwardStep horizon tail) := by
  rw [normalizeWeights_eq_scale horizon, normalizeWeights_eq_scale tail]
  have scaled (a b : ℝ) :
      backwardStep (scaleWeights a horizon) (scaleWeights b tail) =
        scaleWeights (a * b) (backwardStep horizon tail) := by
    funext bin
    simp only [backwardStep, atMost, scaleWeights, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro younger _
    ac_rfl
  rw [scaled, normalizeWeights_scale _ _
    (mul_ne_zero (inv_ne_zero horizon_mass) (inv_ne_zero tail_mass))]

/-- Multiplying the separately normalized prefix and tail and normalizing
at the cut recovers the marginal of the original monotone paths. -/
theorem normalizeCut_eq_marginal (forwardMass : Weights bins) (remaining : List (Weights bins))
    (forward_total : (∑ bin, forwardMass bin) ≠ 0)
    (tail_total : (∑ bin, backwardTail remaining bin) ≠ 0) :
    normalizeWeights (fun bin =>
      normalizeWeights forwardMass bin * normalizeWeights (backwardTail remaining) bin) =
      fun bin => massAt forwardMass remaining bin / totalPathWeight forwardMass remaining := by
  rw [normalizeWeights_eq_scale forwardMass, normalizeWeights_eq_scale (backwardTail remaining)]
  have scaled (a b : ℝ) :
      (fun bin => scaleWeights a forwardMass bin * scaleWeights b (backwardTail remaining) bin) =
        scaleWeights (a * b) (fun bin => forwardMass bin * backwardTail remaining bin) := by
    funext bin
    simp only [scaleWeights]
    ac_rfl
  rw [scaled, normalizeWeights_scale _ _
    (mul_ne_zero (inv_ne_zero forward_total) (inv_ne_zero tail_total))]
  funext bin
  rw [massAt_eq_product, total_eq_cut]
  rfl

end GeoLean.OneStrata.R01.MonotonePath
