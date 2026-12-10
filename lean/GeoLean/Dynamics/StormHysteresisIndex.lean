import Mathlib.Tactic

/-!
# Storm discharge–concentration hysteresis indices

Lloyd, Freer, Johnes, and Collins, *Technical Note: Testing an improved index
for analysing storm discharge–concentration hysteresis*, Hydrology and Earth
System Sciences 20 (2016), 625–632, DOI `10.5194/hess-20-625-2016`; reviewed
publisher PDF SHA-256
`bb76baaad9fa6d295941eff172117d9221d61b5df335ce119d867afe125c5429`.
Equations (1)–(5) are on physical page 4 (printed page 628).

This module proves bounded algebraic subclaims for all five source equations.
Equations (1) and (2) are the two Lawler ratio branches; Eqs. (3) and (4) use
one min–max normalization operation for discharge and turbidity; Eq. (5) is
the difference of normalized rising- and falling-limb turbidity. Nondegenerate
ranges and nonzero ratio denominators are explicit where needed.

Source units are documentation rather than Lean dimensional inference:
discharge is in m³ s⁻¹, turbidity in NTU, normalized values and all three
indices are dimensionless, and sampling intervals are percentages of the
storm discharge range. Raw observations, missing-pair choices, uncertainty
resampling, ANOVA/Kruskal–Wallis/Tukey analysis, numerical figures, and causal
nutrient-transport interpretations are outside this module.
-/

namespace GeoLean.Dynamics.StormHysteresisIndex

open Set

noncomputable section

/-- Equations (3) and (4): min–max normalization, used separately for
discharge `Q` and turbidity `T`. Physical use assumes `minimum < maximum`. -/
def minMaxNormalize (x minimum maximum : ℝ) : ℝ :=
  (x - minimum) / (maximum - minimum)

/-- Equation (1), the clockwise Lawler branch `HI_L = T_RL/T_FL - 1`.
The intended branch has `T_RL > T_FL` and `T_FL ≠ 0`. -/
def lawlerClockwise (rising falling : ℝ) : ℝ :=
  rising / falling - 1

/-- Equation (2), the anticlockwise Lawler branch
`HI_L = -1/(T_RL/T_FL) + 1`. The intended branch has `T_RL < T_FL` and both
`T_RL` and `T_FL` nonzero. -/
def lawlerAnticlockwise (rising falling : ℝ) : ℝ :=
  -1 / (rising / falling) + 1

/-- Equation (5): the proposed index from normalized rising- and falling-limb
turbidity, `HI_new = T_RL_norm - T_FL_norm`. -/
def newHysteresisIndex (risingNormalized fallingNormalized : ℝ) : ℝ :=
  risingNormalized - fallingNormalized

/-- The lower endpoint of a nondegenerate min–max range normalizes to zero. -/
theorem minMaxNormalize_minimum (minimum maximum : ℝ) :
    minMaxNormalize minimum minimum maximum = 0 := by
  simp [minMaxNormalize]

/-- The upper endpoint of a nondegenerate min–max range normalizes to one. -/
theorem minMaxNormalize_maximum (minimum maximum : ℝ)
    (rangePositive : minimum < maximum) :
    minMaxNormalize maximum minimum maximum = 1 := by
  have rangeNonzero : maximum - minimum ≠ 0 := sub_ne_zero.mpr rangePositive.ne'
  exact div_self rangeNonzero

/-- Every value between the storm minimum and maximum has normalized value in
`[0,1]`. -/
theorem minMaxNormalize_mem_Icc (x minimum maximum : ℝ)
    (rangePositive : minimum < maximum)
    (aboveMinimum : minimum ≤ x) (belowMaximum : x ≤ maximum) :
    minMaxNormalize x minimum maximum ∈ Icc 0 1 := by
  have rangeNonnegative : 0 ≤ maximum - minimum := sub_nonneg.mpr rangePositive.le
  constructor
  · exact div_nonneg (sub_nonneg.mpr aboveMinimum) rangeNonnegative
  · rw [minMaxNormalize, div_le_one (sub_pos.mpr rangePositive)]
    exact sub_le_sub_right belowMaximum minimum

/-- Min–max normalization removes a common additive baseline shift. -/
theorem minMaxNormalize_add (x minimum maximum shift : ℝ) :
    minMaxNormalize (x + shift) (minimum + shift) (maximum + shift) =
      minMaxNormalize x minimum maximum := by
  unfold minMaxNormalize
  ring

/-- Positive rescaling of all raw values leaves min–max normalization fixed. -/
theorem minMaxNormalize_mul (x minimum maximum scale : ℝ)
    (scaleNonzero : scale ≠ 0) :
    minMaxNormalize (scale * x) (scale * minimum) (scale * maximum) =
      minMaxNormalize x minimum maximum := by
  unfold minMaxNormalize
  have numerator : scale * x - scale * minimum = scale * (x - minimum) := by ring
  have denominator : scale * maximum - scale * minimum =
      scale * (maximum - minimum) := by ring
  rw [numerator, denominator, mul_div_mul_left _ _ scaleNonzero]

/-- Equation (5), expanded to raw rising/falling turbidity through Eq. (4),
is the raw difference divided by the nondegenerate turbidity range. -/
theorem newHysteresisIndex_raw (rising falling minimum maximum : ℝ)
    (rangePositive : minimum < maximum) :
    newHysteresisIndex
      (minMaxNormalize rising minimum maximum)
      (minMaxNormalize falling minimum maximum) =
        (rising - falling) / (maximum - minimum) := by
  have rangeNonzero : maximum - minimum ≠ 0 := sub_ne_zero.mpr rangePositive.ne'
  unfold newHysteresisIndex minMaxNormalize
  field_simp [rangeNonzero]
  ring

/-- The proposed Eq. (5) index lies in `[-1,1]` when both normalized limb
values lie in `[0,1]`. -/
theorem newHysteresisIndex_mem_Icc (risingNormalized fallingNormalized : ℝ)
    (risingBounds : risingNormalized ∈ Icc 0 1)
    (fallingBounds : fallingNormalized ∈ Icc 0 1) :
    newHysteresisIndex risingNormalized fallingNormalized ∈ Icc (-1) 1 := by
  rcases risingBounds with ⟨risingNonnegative, risingAtMostOne⟩
  rcases fallingBounds with ⟨fallingNonnegative, fallingAtMostOne⟩
  constructor <;> unfold newHysteresisIndex <;> linarith

/-- Raw rising/falling turbidity values inside a common nondegenerate storm
range give an Eq. (5) index in `[-1,1]`. -/
theorem newHysteresisIndex_raw_mem_Icc
    (rising falling minimum maximum : ℝ)
    (rangePositive : minimum < maximum)
    (risingAboveMinimum : minimum ≤ rising)
    (risingBelowMaximum : rising ≤ maximum)
    (fallingAboveMinimum : minimum ≤ falling)
    (fallingBelowMaximum : falling ≤ maximum) :
    newHysteresisIndex
      (minMaxNormalize rising minimum maximum)
      (minMaxNormalize falling minimum maximum) ∈ Icc (-1) 1 := by
  exact newHysteresisIndex_mem_Icc _ _
    (minMaxNormalize_mem_Icc rising minimum maximum rangePositive
      risingAboveMinimum risingBelowMaximum)
    (minMaxNormalize_mem_Icc falling minimum maximum rangePositive
      fallingAboveMinimum fallingBelowMaximum)

/-- The absolute value of Eq. (5) is at most one on normalized inputs. -/
theorem abs_newHysteresisIndex_le_one (risingNormalized fallingNormalized : ℝ)
    (risingBounds : risingNormalized ∈ Icc 0 1)
    (fallingBounds : fallingNormalized ∈ Icc 0 1) :
    |newHysteresisIndex risingNormalized fallingNormalized| ≤ 1 := by
  exact abs_le.mpr (newHysteresisIndex_mem_Icc _ _ risingBounds fallingBounds)

/-- Eq. (5) is positive exactly when normalized rising-limb turbidity exceeds
falling-limb turbidity, matching the source's clockwise sign convention. -/
theorem newHysteresisIndex_pos_iff (risingNormalized fallingNormalized : ℝ) :
    0 < newHysteresisIndex risingNormalized fallingNormalized ↔
      fallingNormalized < risingNormalized := by
  exact sub_pos

/-- Eq. (5) is negative exactly when normalized rising-limb turbidity is below
falling-limb turbidity, matching the source's anticlockwise sign convention. -/
theorem newHysteresisIndex_neg_iff (risingNormalized fallingNormalized : ℝ) :
    newHysteresisIndex risingNormalized fallingNormalized < 0 ↔
      risingNormalized < fallingNormalized := by
  exact sub_neg

/-- Eq. (5) is zero exactly when the paired normalized limb values agree. -/
theorem newHysteresisIndex_eq_zero_iff (risingNormalized fallingNormalized : ℝ) :
    newHysteresisIndex risingNormalized fallingNormalized = 0 ↔
      risingNormalized = fallingNormalized := by
  exact sub_eq_zero

/-- Exchanging the rising and falling limbs reverses the sign of Eq. (5). -/
theorem newHysteresisIndex_swap (risingNormalized fallingNormalized : ℝ) :
    newHysteresisIndex fallingNormalized risingNormalized =
      -newHysteresisIndex risingNormalized fallingNormalized := by
  unfold newHysteresisIndex
  ring

/-- On the positive clockwise branch, Eq. (1) is strictly positive. -/
theorem lawlerClockwise_pos (rising falling : ℝ)
    (fallingPositive : 0 < falling) (clockwise : falling < rising) :
    0 < lawlerClockwise rising falling := by
  have ratioAboveOne : 1 < rising / falling := by
    rw [lt_div_iff₀ fallingPositive]
    simpa using clockwise
  unfold lawlerClockwise
  linarith

/-- On the positive anticlockwise branch, Eq. (2) simplifies to
`1 - T_FL/T_RL`. -/
theorem lawlerAnticlockwise_eq_one_sub (rising falling : ℝ)
    (risingNonzero : rising ≠ 0) (fallingNonzero : falling ≠ 0) :
    lawlerAnticlockwise rising falling = 1 - falling / rising := by
  have ratioNonzero : rising / falling ≠ 0 :=
    div_ne_zero risingNonzero fallingNonzero
  unfold lawlerAnticlockwise
  field_simp [ratioNonzero, risingNonzero, fallingNonzero]
  ring

/-- On the positive anticlockwise branch, Eq. (2) is strictly negative. -/
theorem lawlerAnticlockwise_neg (rising falling : ℝ)
    (risingPositive : 0 < rising) (anticlockwise : rising < falling) :
    lawlerAnticlockwise rising falling < 0 := by
  rw [lawlerAnticlockwise_eq_one_sub _ _ risingPositive.ne'
    (ne_of_gt (lt_trans risingPositive anticlockwise))]
  have ratioAboveOne : 1 < falling / rising := by
    rw [lt_div_iff₀ risingPositive]
    simpa using anticlockwise
  linarith

/-- Equal positive limb values make both Lawler branches zero. -/
theorem lawlerBranches_eq_zero_of_equal (value : ℝ) (valuePositive : 0 < value) :
    lawlerClockwise value value = 0 ∧ lawlerAnticlockwise value value = 0 := by
  constructor
  · unfold lawlerClockwise
    rw [div_self valuePositive.ne']
    ring
  · rw [lawlerAnticlockwise_eq_one_sub _ _ valuePositive.ne' valuePositive.ne']
    rw [div_self valuePositive.ne']
    ring

#print axioms minMaxNormalize
#print axioms lawlerClockwise
#print axioms lawlerAnticlockwise
#print axioms newHysteresisIndex
#print axioms minMaxNormalize_minimum
#print axioms minMaxNormalize_maximum
#print axioms minMaxNormalize_mem_Icc
#print axioms minMaxNormalize_add
#print axioms minMaxNormalize_mul
#print axioms newHysteresisIndex_raw
#print axioms newHysteresisIndex_mem_Icc
#print axioms newHysteresisIndex_raw_mem_Icc
#print axioms abs_newHysteresisIndex_le_one
#print axioms newHysteresisIndex_pos_iff
#print axioms newHysteresisIndex_neg_iff
#print axioms newHysteresisIndex_eq_zero_iff
#print axioms newHysteresisIndex_swap
#print axioms lawlerClockwise_pos
#print axioms lawlerAnticlockwise_eq_one_sub
#print axioms lawlerAnticlockwise_neg
#print axioms lawlerBranches_eq_zero_of_equal

end

end GeoLean.Dynamics.StormHysteresisIndex
