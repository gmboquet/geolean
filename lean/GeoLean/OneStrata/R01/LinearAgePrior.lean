import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact endpoint interpolation in the producer's second-pass age prior,
after the branch that chooses effective endpoint ages. -/

namespace GeoLean.OneStrata.R01.LinearAgePrior

noncomputable def referenceAge (bottomHeight topHeight bottomAge topAge height : ℝ) : ℝ :=
  bottomAge + ((height - bottomHeight) / (topHeight - bottomHeight)) * (topAge - bottomAge)

theorem referenceAge_endpoints {bottomHeight topHeight : ℝ} (bottomAge topAge : ℝ)
    (ordered : bottomHeight < topHeight) :
    referenceAge bottomHeight topHeight bottomAge topAge bottomHeight = bottomAge ∧
    referenceAge bottomHeight topHeight bottomAge topAge topHeight = topAge := by
  constructor
  · simp [referenceAge]
  · have h : topHeight - bottomHeight ≠ 0 := (sub_pos.mpr ordered).ne'
    unfold referenceAge
    rw [div_self h, one_mul]
    ring

theorem referenceAge_antitone {bottomHeight topHeight bottomAge topAge : ℝ}
    (heightOrder : bottomHeight < topHeight) (ageOrder : topAge ≤ bottomAge) :
    Antitone (referenceAge bottomHeight topHeight bottomAge topAge) := by
  intro lower upper ordered
  have fractions : (lower - bottomHeight) / (topHeight - bottomHeight) ≤
      (upper - bottomHeight) / (topHeight - bottomHeight) :=
    div_le_div_of_nonneg_right (sub_le_sub_right ordered _) (sub_pos.mpr heightOrder).le
  unfold referenceAge
  exact add_le_add_left (mul_le_mul_of_nonpos_right fractions (sub_nonpos.mpr ageOrder)) _

theorem clampedReferenceAge_antitone {bottomHeight topHeight bottomAge topAge : ℝ}
    (gridMin gridMax : ℝ) (heightOrder : bottomHeight < topHeight) (ageOrder : topAge ≤ bottomAge) :
    Antitone (fun h => min (max (referenceAge bottomHeight topHeight bottomAge topAge h) gridMin) gridMax) :=
  fun _ _ ordered => min_le_min (max_le_max (referenceAge_antitone heightOrder ageOrder ordered) le_rfl) le_rfl

noncomputable def gaussianLogWeight (strength sigma reference age : ℝ) : ℝ :=
  -(strength * ((age - reference) / sigma) ^ 2) / 2

theorem gaussianLogWeight_nonpositive {strength sigma reference age : ℝ}
    (nonnegative : 0 ≤ strength) : gaussianLogWeight strength sigma reference age ≤ 0 := by
  unfold gaussianLogWeight
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg nonnegative (sq_nonneg _))) (by norm_num)

/-- The source subtracts a common row maximum before scaling by the prior
strength and count. This shift leaves differences between bin logs intact. -/
theorem centered_gaussian_log_difference
    (strength count sigma reference first second rowMax : ℝ) :
    strength * count * (gaussianLogWeight 1 sigma reference first - rowMax) -
        strength * count * (gaussianLogWeight 1 sigma reference second - rowMax) =
      gaussianLogWeight (strength * count) sigma reference first -
        gaussianLogWeight (strength * count) sigma reference second := by
  unfold gaussianLogWeight
  ring

/-- A prior formed from first-pass endpoints can change at the very same
height and age bin when those endpoints change. -/
theorem stale_prior_can_change_bin_weight :
    gaussianLogWeight 1 1 (referenceAge 0 2 200 100 1) 150 ≠
      gaussianLogWeight 1 1 (referenceAge 0 2 300 100 1) 150 := by
  norm_num [gaussianLogWeight, referenceAge]

end GeoLean.OneStrata.R01.LinearAgePrior
