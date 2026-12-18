import GeoLean.Numerics.MonotoneBracket
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Exact left rarefaction and right shock branches for a resting exterior
reservoir facing a positive-depth receiver on the same bed. -/
namespace GeoLean.Dynamics.RestReservoirContinuation

open Set
open GeoLean.Numerics.MonotoneBracket (existsUnique_zero_of_decreasing_bracket)

noncomputable def leftVelocity (gravity reservoirWave depth : ℝ) : ℝ :=
  2 * (reservoirWave - Real.sqrt (gravity * depth))

noncomputable def rightVelocity (gravity receivingDepth receivingVelocity depth : ℝ) : ℝ :=
  receivingVelocity + (depth - receivingDepth) *
    Real.sqrt (gravity * (1 / depth + 1 / receivingDepth) / 2)

noncomputable def rightShockIncrement (gravity receivingDepth depth : ℝ) : ℝ :=
  Real.sqrt (gravity * ((receivingDepth + receivingDepth ^ 2 / depth) / 2))

theorem left_velocity_continuous (gravity reservoirWave : ℝ) :
    Continuous (leftVelocity gravity reservoirWave) := by
  unfold leftVelocity
  exact continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id).sqrt)

theorem right_velocity_continuous_on {gravity receivingDepth receivingVelocity upper : ℝ}
    (receiverPositive : 0 < receivingDepth) :
    ContinuousOn (rightVelocity gravity receivingDepth receivingVelocity) (Icc receivingDepth upper) := by
  have reciprocal : ContinuousOn (fun depth : ℝ => 1 / depth) (Icc receivingDepth upper) :=
    continuousOn_const.div continuousOn_id (fun _ hd => (receiverPositive.trans_le hd.1).ne')
  have argument : ContinuousOn
      (fun depth : ℝ => gravity * (1 / depth + 1 / receivingDepth) / 2) (Icc receivingDepth upper) :=
    (continuousOn_const.mul (reciprocal.add continuousOn_const)).div_const _
  unfold rightVelocity
  exact continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul argument.sqrt)

/-- On positive depth the shock curve has a product form whose two
nonnegative factors are nondecreasing above the receiver. -/
theorem right_velocity_factorized {gravity receivingDepth receivingVelocity depth : ℝ}
    (receiverPositive : 0 < receivingDepth) (depthPositive : 0 < depth) :
    rightVelocity gravity receivingDepth receivingVelocity depth =
      receivingVelocity + (1 - receivingDepth / depth) *
        Real.sqrt (gravity * (depth * (depth + receivingDepth)) / (2 * receivingDepth)) := by
  have radicand : gravity * (depth * (depth + receivingDepth)) / (2 * receivingDepth) =
      depth ^ 2 * (gravity * (1 / depth + 1 / receivingDepth) / 2) := by
    field_simp [depthPositive.ne', receiverPositive.ne'] <;> ring
  have factor : (1 - receivingDepth / depth) * depth = depth - receivingDepth := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ depthPositive.ne']
  unfold rightVelocity
  rw [radicand, Real.sqrt_mul (sq_nonneg depth), Real.sqrt_sq depthPositive.le, ← mul_assoc, factor]

theorem right_velocity_monotone_on {gravity receivingDepth receivingVelocity upper : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (receiverPositive : 0 < receivingDepth) :
    MonotoneOn (rightVelocity gravity receivingDepth receivingVelocity) (Icc receivingDepth upper) := by
  intro a ha b hb ordered
  have aPositive := receiverPositive.trans_le ha.1
  have bPositive := receiverPositive.trans_le hb.1
  rw [right_velocity_factorized receiverPositive aPositive, right_velocity_factorized receiverPositive bPositive]
  have fraction := div_le_div_of_nonneg_left receiverPositive.le aPositive ordered
  have factor : 1 - receivingDepth / a ≤ 1 - receivingDepth / b := sub_le_sub_left fraction _
  have aFactor : 0 ≤ 1 - receivingDepth / a :=
    sub_nonneg.mpr ((div_le_one aPositive).2 ha.1)
  have bFactor : 0 ≤ 1 - receivingDepth / b := aFactor.trans factor
  have product : a * (a + receivingDepth) ≤ b * (b + receivingDepth) :=
    (mul_le_mul_of_nonneg_right ordered (add_nonneg aPositive.le receiverPositive.le)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right ordered _) bPositive.le)
  have root : Real.sqrt (gravity * (a * (a + receivingDepth)) / (2 * receivingDepth)) ≤
      Real.sqrt (gravity * (b * (b + receivingDepth)) / (2 * receivingDepth)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left product gravityNonnegative) (by positivity))
  exact add_le_add_left
    ((mul_le_mul_of_nonneg_right factor (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left root bFactor)) _

/-- A receiving curve and exterior rarefaction have a unique intersection
on any admitted positive-depth bracket above the receiving depth. -/
theorem continuation_velocity_bracket
    {gravity reservoirWave receivingDepth receivingVelocity lowerDepth upperDepth : ℝ}
    (gravityPositive : 0 < gravity) (receiverPositive : 0 < receivingDepth)
    (receiverBelow : receivingDepth ≤ lowerDepth) (ordered : lowerDepth ≤ upperDepth)
    (lower : rightVelocity gravity receivingDepth receivingVelocity lowerDepth ≤
      leftVelocity gravity reservoirWave lowerDepth)
    (upper : leftVelocity gravity reservoirWave upperDepth ≤
      rightVelocity gravity receivingDepth receivingVelocity upperDepth) :
    ∃! depth, depth ∈ Icc lowerDepth upperDepth ∧
      leftVelocity gravity reservoirWave depth = rightVelocity gravity receivingDepth receivingVelocity depth := by
  let difference := fun depth => leftVelocity gravity reservoirWave depth -
    rightVelocity gravity receivingDepth receivingVelocity depth
  have rightContinuous : ContinuousOn (rightVelocity gravity receivingDepth receivingVelocity)
      (Icc receivingDepth upperDepth) := right_velocity_continuous_on receiverPositive
  have subset : Icc lowerDepth upperDepth ⊆ Icc receivingDepth upperDepth :=
    fun _ hd => ⟨receiverBelow.trans hd.1, hd.2⟩
  have continuous : ContinuousOn difference (Icc lowerDepth upperDepth) :=
    (left_velocity_continuous gravity reservoirWave).continuousOn.sub (rightContinuous.mono subset)
  have decreasing : StrictAntiOn difference (Icc lowerDepth upperDepth) := by
    intro a ha b hb order
    have depthNonnegative : 0 ≤ a := (receiverPositive.trans_le (receiverBelow.trans ha.1)).le
    have leftWave : Real.sqrt (gravity * a) < Real.sqrt (gravity * b) :=
      Real.sqrt_lt_sqrt (mul_nonneg gravityPositive.le depthNonnegative)
        (mul_lt_mul_of_pos_left order gravityPositive)
    have right := right_velocity_monotone_on (receivingVelocity := receivingVelocity)
      gravityPositive.le receiverPositive (subset ha) (subset hb) order.le
    dsimp only [difference, leftVelocity]
    linarith only [leftWave, right]
  have bound := existsUnique_zero_of_decreasing_bracket ordered continuous decreasing
    (sub_nonneg.mpr lower) (sub_nonpos.mpr upper)
  simpa only [difference, sub_eq_zero] using bound

/-- The receiving-to-sonic bracket selects the critical-face branch. -/
theorem wet_continuation_unique {gravity height reservoirWave receivingDepth receivingVelocity : ℝ}
    (gravityPositive : 0 < gravity) (receiverPositive : 0 < receivingDepth)
    (ordered : receivingDepth ≤ 4 * height / 9)
    (lower : receivingVelocity ≤ leftVelocity gravity reservoirWave receivingDepth)
    (upper : leftVelocity gravity reservoirWave (4 * height / 9) ≤
      rightVelocity gravity receivingDepth receivingVelocity (4 * height / 9)) :
    ∃! depth, depth ∈ Icc receivingDepth (4 * height / 9) ∧
      leftVelocity gravity reservoirWave depth = rightVelocity gravity receivingDepth receivingVelocity depth :=
  continuation_velocity_bracket gravityPositive receiverPositive le_rfl ordered
    (by simpa only [rightVelocity, sub_self, zero_mul, add_zero] using lower) upper

theorem sonic_depth_wave {gravity height reservoirWave : ℝ} (waveNonnegative : 0 ≤ reservoirWave)
    (reservoir : reservoirWave ^ 2 = gravity * height) :
    Real.sqrt (gravity * (4 * height / 9)) = 2 * reservoirWave / 3 := by
  have radicand : gravity * (4 * height / 9) = (2 * reservoirWave / 3) ^ 2 := by
    linear_combination (-4 / 9 : ℝ) * reservoir
  rw [radicand, Real.sqrt_sq (by positivity)]

/-- The entire left fan stays outward of the section in the direction into
the receiving domain, with equality allowed at the sonic tail. -/
theorem rarefaction_tail_nonnegative {gravity height reservoirWave depth : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (waveNonnegative : 0 ≤ reservoirWave)
    (reservoir : reservoirWave ^ 2 = gravity * height) (belowSonic : depth ≤ 4 * height / 9) :
    0 ≤ leftVelocity gravity reservoirWave depth - Real.sqrt (gravity * depth) := by
  have wave := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left belowSonic gravityNonnegative)
  rw [sonic_depth_wave waveNonnegative reservoir] at wave
  unfold leftVelocity
  linarith only [wave]

/-- The shock moves no faster than twice the exterior wave speed. The
stronger first bound retains one copy of the star-state wave speed. -/
theorem downstream_shock_speed_bound {gravity receivingDepth depth reservoirWave : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (receiverPositive : 0 < receivingDepth)
    (ordered : receivingDepth ≤ depth) :
    leftVelocity gravity reservoirWave depth + rightShockIncrement gravity receivingDepth depth ≤
      2 * reservoirWave - Real.sqrt (gravity * depth) ∧
    leftVelocity gravity reservoirWave depth + rightShockIncrement gravity receivingDepth depth ≤
      2 * reservoirWave := by
  have depthPositive := receiverPositive.trans_le ordered
  have correction : receivingDepth ^ 2 / depth ≤ receivingDepth := by
    apply (div_le_iff₀ depthPositive).2
    simpa only [pow_two] using mul_le_mul_of_nonneg_left ordered receiverPositive.le
  have mean : (receivingDepth + receivingDepth ^ 2 / depth) / 2 ≤ depth := by
    linarith only [ordered, correction]
  have wave := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left mean gravityNonnegative)
  have upper : leftVelocity gravity reservoirWave depth + rightShockIncrement gravity receivingDepth depth ≤
      2 * reservoirWave - Real.sqrt (gravity * depth) := by
    unfold leftVelocity rightShockIncrement
    linarith only [wave]
  exact ⟨upper, upper.trans (sub_le_self _ (Real.sqrt_nonneg _))⟩

#print axioms continuation_velocity_bracket
#print axioms wet_continuation_unique
#print axioms sonic_depth_wave
#print axioms rarefaction_tail_nonnegative
#print axioms downstream_shock_speed_bound

end GeoLean.Dynamics.RestReservoirContinuation
