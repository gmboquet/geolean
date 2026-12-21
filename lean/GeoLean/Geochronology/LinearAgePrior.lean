import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Linear age interpolation between two heights, monotonicity under
clipping and the effect of common shifts on Gaussian log weights. -/

namespace GeoLean.Geochronology.LinearAgePrior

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

/-- Subtracting a common value preserves pairwise differences in log weights. -/
theorem centered_gaussian_log_difference
    (strength count sigma reference first second rowMax : ℝ) :
    strength * count * (gaussianLogWeight 1 sigma reference first - rowMax) -
        strength * count * (gaussianLogWeight 1 sigma reference second - rowMax) =
      gaussianLogWeight (strength * count) sigma reference first -
        gaussianLogWeight (strength * count) sigma reference second := by
  unfold gaussianLogWeight
  ring

end GeoLean.Geochronology.LinearAgePrior
