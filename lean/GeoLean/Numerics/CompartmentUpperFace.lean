import GeoLean.Numerics.CompartmentCoefficientEnvelope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Upper-face and finite-horizon checks for a positive affine compartment slab. -/

namespace GeoLean.Numerics.CompartmentUpperFace

open ConservativeCompartmentSeries CompartmentCoefficientEnvelope Set
open scoped BigOperators

section AffineRates

variable {Cell : Type*} [Fintype Cell] [DecidableEq Cell]

/-- The upper-face expression uses the signed diagonal at the cap. -/
def upperFaceRate (upper : Cell → Cell → ℝ) (cap : Cell → ℝ) (upperSource : ℝ) (i : Cell) : ℝ :=
  transition upper cap i + upperSource

/-- The whole-box growth ceiling drops any favorable diagonal loss. -/
def growthCoefficients (upper : Cell → Cell → ℝ) (i j : Cell) : ℝ :=
  if i = j then max 0 (upper i j) else upper i j

def growthCeiling (upper : Cell → Cell → ℝ) (cap : Cell → ℝ) (upperSource : ℝ) (i : Cell) : ℝ :=
  transition (growthCoefficients upper) cap i + upperSource

theorem transition_diagonal_add_offDiagonal (matrix : Cell → Cell → ℝ) (state : Cell → ℝ) (i : Cell) :
    transition matrix state i = matrix i i * state i +
      ∑ j ∈ Finset.univ.erase i, matrix i j * state j := by
  unfold transition
  exact (Finset.add_sum_erase Finset.univ (fun j => matrix i j * state j) (Finset.mem_univ i)).symm

theorem upperFaceRate_eq_native (upper : Cell → Cell → ℝ) (cap : Cell → ℝ) (upperSource : ℝ) (i : Cell) :
    upperFaceRate upper cap upperSource i =
      upper i i * cap i + (∑ j ∈ Finset.univ.erase i, upper i j * cap j) + upperSource := by
  rw [upperFaceRate, transition_diagonal_add_offDiagonal]

theorem growthCeiling_eq_native (upper : Cell → Cell → ℝ) (cap : Cell → ℝ) (upperSource : ℝ) (i : Cell) :
    growthCeiling upper cap upperSource i =
      max 0 (upper i i) * cap i + (∑ j ∈ Finset.univ.erase i, upper i j * cap j) + upperSource := by
  have offDiagonal :
      (∑ j ∈ Finset.univ.erase i, growthCoefficients upper i j * cap j) =
        ∑ j ∈ Finset.univ.erase i, upper i j * cap j := by
    apply Finset.sum_congr rfl
    intro j member
    have distinct : i ≠ j := fun same => (Finset.mem_erase.mp member).1 same.symm
    simp only [growthCoefficients, if_neg distinct]
  rw [growthCeiling, transition_diagonal_add_offDiagonal, offDiagonal]
  simp only [growthCoefficients, if_pos rfl]

theorem affine_rate_le_upperFaceRate (actual upper : Cell → Cell → ℝ) (state cap : Cell → ℝ)
    (source upperSource : ℝ) (i : Cell)
    (coefficientOrder : ∀ a b, actual a b ≤ upper a b)
    (sourceOrder : source ≤ upperSource)
    (offDiagonal : ∀ j, i ≠ j → 0 ≤ upper i j)
    (admitted : ∀ j, 0 ≤ state j ∧ state j ≤ cap j) (onFace : state i = cap i) :
    transition actual state i + source ≤ upperFaceRate upper cap upperSource i := by
  have ordered := transition_coefficient_order actual upper state coefficientOrder (fun j => (admitted j).1) i
  have face : transition upper state i ≤ transition upper cap i := by
    unfold transition
    apply Finset.sum_le_sum
    intro j _
    by_cases same : i = j
    · subst j
      rw [onFace]
    · exact mul_le_mul_of_nonneg_left (admitted j).2 (offDiagonal j same)
  exact (add_le_add ordered sourceOrder).trans (add_le_add_right face upperSource)

/-- A nonpositive checked upper-face rate gives an inward or tangent actual rate on that face. -/
theorem inward_upper_face (actual upper : Cell → Cell → ℝ) (state cap : Cell → ℝ)
    (source upperSource : ℝ) (i : Cell)
    (coefficientOrder : ∀ a b, actual a b ≤ upper a b)
    (sourceOrder : source ≤ upperSource)
    (offDiagonal : ∀ j, i ≠ j → 0 ≤ upper i j)
    (admitted : ∀ j, 0 ≤ state j ∧ state j ≤ cap j) (onFace : state i = cap i)
    (faceInward : upperFaceRate upper cap upperSource i ≤ 0) :
    transition actual state i + source ≤ 0 :=
  (affine_rate_le_upperFaceRate actual upper state cap source upperSource i
    coefficientOrder sourceOrder offDiagonal admitted onFace).trans faceInward

private theorem growth_coefficient_nonnegative (upper : Cell → Cell → ℝ) (i j : Cell)
    (offDiagonal : ∀ k, i ≠ k → 0 ≤ upper i k) : 0 ≤ growthCoefficients upper i j := by
  by_cases same : i = j
  · simpa only [growthCoefficients, if_pos same] using (le_max_left 0 (upper i j))
  · simpa only [growthCoefficients, if_neg same] using offDiagonal j same

theorem growthCeiling_nonnegative (upper : Cell → Cell → ℝ) (cap : Cell → ℝ) (upperSource : ℝ) (i : Cell)
    (offDiagonal : ∀ j, i ≠ j → 0 ≤ upper i j) (capsNonnegative : ∀ j, 0 ≤ cap j)
    (sourceNonnegative : 0 ≤ upperSource) : 0 ≤ growthCeiling upper cap upperSource i := by
  unfold growthCeiling transition
  exact add_nonneg (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (growth_coefficient_nonnegative upper i j offDiagonal) (capsNonnegative j))) sourceNonnegative

theorem affine_rate_le_growthCeiling (actual upper : Cell → Cell → ℝ) (state cap : Cell → ℝ)
    (source upperSource : ℝ) (i : Cell)
    (coefficientOrder : ∀ a b, actual a b ≤ upper a b)
    (sourceOrder : source ≤ upperSource) (offDiagonal : ∀ j, i ≠ j → 0 ≤ upper i j)
    (admitted : ∀ j, 0 ≤ state j ∧ state j ≤ cap j) :
    transition actual state i + source ≤ growthCeiling upper cap upperSource i := by
  have inflated : ∀ a b, actual a b ≤ growthCoefficients upper a b := by
    intro a b
    apply (coefficientOrder a b).trans
    by_cases same : a = b
    · simpa only [growthCoefficients, if_pos same] using (le_max_right 0 (upper a b))
    · simp only [growthCoefficients, if_neg same, le_rfl]
  have ordered := transition_coefficient_order actual (growthCoefficients upper) state inflated
    (fun j => (admitted j).1) i
  have boxed : transition (growthCoefficients upper) state i ≤ transition (growthCoefficients upper) cap i := by
    unfold transition
    exact Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (admitted j).2 (growth_coefficient_nonnegative upper i j offDiagonal))
  exact (add_le_add ordered sourceOrder).trans (add_le_add_right boxed upperSource)

end AffineRates

/-- Integrate a derivative ceiling along a covered scalar prefix. -/
theorem prefix_increment_le_of_derivative (state rate : ℝ → ℝ) {elapsed ceiling : ℝ}
    (elapsedNonnegative : 0 ≤ elapsed) (continuous : ContinuousOn state (Icc 0 elapsed))
    (derivative : ∀ t ∈ Ioo 0 elapsed, HasDerivAt state (rate t) t)
    (rateCovered : ∀ t ∈ Ioo 0 elapsed, rate t ≤ ceiling) :
    state elapsed - state 0 ≤ elapsed * ceiling := by
  let shifted : ℝ → ℝ := fun t => state t - ceiling * t
  have derivativeShifted (t : ℝ) (inside : t ∈ interior (Icc 0 elapsed)) :
      HasDerivWithinAt shifted (rate t - ceiling) (interior (Icc 0 elapsed)) t := by
    have within : t ∈ Ioo 0 elapsed := by simpa only [interior_Icc] using inside
    have line : HasDerivAt (fun u : ℝ => ceiling * u) ceiling t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul ceiling
    exact ((derivative t within).sub line).hasDerivWithinAt
  have decreasing : AntitoneOn shifted (Icc 0 elapsed) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 elapsed)
      (continuous.sub (continuous_const.mul continuous_id).continuousOn) derivativeShifted
      (fun t inside => sub_nonpos.mpr (rateCovered t (by simpa only [interior_Icc] using inside)))
  have h : shifted elapsed ≤ shifted 0 :=
    decreasing ⟨le_rfl, elapsedNonnegative⟩ ⟨elapsedNonnegative, le_rfl⟩ elapsedNonnegative
  simp only [shifted, mul_zero, sub_zero] at h
  rw [mul_comm elapsed ceiling]
  linarith only [h]

theorem at_most_cap_of_increment {opening value openingUpper elapsed duration ceiling cap : ℝ}
    (openingCovered : opening ≤ openingUpper) (elapsedBound : elapsed ≤ duration)
    (ceilingNonnegative : 0 ≤ ceiling) (increment : value - opening ≤ elapsed * ceiling)
    (horizonFits : openingUpper + duration * ceiling ≤ cap) : value ≤ cap := by
  have withinBudget := mul_le_mul_of_nonneg_right elapsedBound ceilingNonnegative
  linarith only [openingCovered, withinBudget, increment, horizonFits]

/-- A covered prefix ending strictly before the horizon cannot reach the cap
when the opening is strictly interior and the nonnegative growth budget fits. -/
theorem strict_before_horizon_of_increment {opening value openingUpper elapsed duration ceiling cap : ℝ}
    (openingCovered : opening ≤ openingUpper) (openingStrict : opening < cap) (earlier : elapsed < duration)
    (ceilingNonnegative : 0 ≤ ceiling) (increment : value - opening ≤ elapsed * ceiling)
    (horizonFits : openingUpper + duration * ceiling ≤ cap) : value < cap := by
  by_cases positive : 0 < ceiling
  · have withinBudget := mul_lt_mul_of_pos_right earlier positive
    linarith only [openingCovered, withinBudget, increment, horizonFits]
  · have zero : ceiling = 0 := le_antisymm (le_of_not_gt positive) ceilingNonnegative
    rw [zero, mul_zero] at increment
    linarith only [increment, openingStrict]

end GeoLean.Numerics.CompartmentUpperFace
