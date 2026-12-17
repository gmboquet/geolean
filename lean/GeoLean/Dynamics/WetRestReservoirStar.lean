import GeoLean.Dynamics.DryInflowFaceEntropy
import GeoLean.Dynamics.RestReservoirContinuation

/-! Exact star-state trace when the exterior resting reservoir's
rarefaction tail has passed to the exterior side of the mouth. -/
namespace GeoLean.Dynamics.WetRestReservoirStar

open Set
open RestReservoirContinuation
open DryInflowFaceEntropy (axialFlux)

theorem mouth_star_existsUnique {gravity height reservoirWave receivingDepth receivingVelocity : ℝ}
    (gravityPositive : 0 < gravity) (receiverPositive : 0 < receivingDepth)
    (waveNonnegative : 0 ≤ reservoirWave) (reservoir : reservoirWave ^ 2 = gravity * height)
    (depthOrder : receivingDepth ≤ height)
    (lower : rightVelocity gravity receivingDepth receivingVelocity (max receivingDepth (4 * height / 9)) ≤
      leftVelocity gravity reservoirWave (max receivingDepth (4 * height / 9)))
    (upper : 0 ≤ rightVelocity gravity receivingDepth receivingVelocity height) :
    ∃! depth, depth ∈ Icc (max receivingDepth (4 * height / 9)) height ∧
      leftVelocity gravity reservoirWave depth = rightVelocity gravity receivingDepth receivingVelocity depth := by
  have heightPositive := receiverPositive.trans_le depthOrder
  have bounded : max receivingDepth (4 * height / 9) ≤ height :=
    max_le depthOrder (by linarith only [heightPositive])
  have leftAtRest : leftVelocity gravity reservoirWave height = 0 := by
    unfold leftVelocity
    rw [← reservoir, Real.sqrt_sq waveNonnegative, sub_self, mul_zero]
  exact continuation_velocity_bracket gravityPositive receiverPositive (le_max_left _ _) bounded lower
    (by rw [leftAtRest]; exact upper)

/-- The boundary state lies on the inward, subcritical arm of the left
curve. Strictness excludes its sonic and resting endpoints. -/
theorem mouth_velocity_bounds {gravity height reservoirWave depth : ℝ}
    (gravityPositive : 0 < gravity) (heightPositive : 0 < height)
    (waveNonnegative : 0 ≤ reservoirWave) (reservoir : reservoirWave ^ 2 = gravity * height)
    (aboveSonic : 4 * height / 9 ≤ depth) (belowRest : depth ≤ height) :
    0 ≤ leftVelocity gravity reservoirWave depth ∧
      leftVelocity gravity reservoirWave depth ≤ Real.sqrt (gravity * depth) ∧
      (depth < height → 0 < leftVelocity gravity reservoirWave depth) ∧
      (4 * height / 9 < depth → leftVelocity gravity reservoirWave depth < Real.sqrt (gravity * depth)) := by
  have sonicPositive : 0 < 4 * height / 9 := by positivity
  have depthPositive := sonicPositive.trans_le aboveSonic
  have atRest : Real.sqrt (gravity * height) = reservoirWave := by
    rw [← reservoir, Real.sqrt_sq waveNonnegative]
  have fromSonic := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left aboveSonic gravityPositive.le)
  have toRest := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left belowRest gravityPositive.le)
  rw [sonic_depth_wave waveNonnegative reservoir] at fromSonic
  rw [atRest] at toRest
  unfold leftVelocity
  refine ⟨by linarith only [toRest], by linarith only [fromSonic], ?_, ?_⟩
  · intro strict
    have wave := Real.sqrt_lt_sqrt (mul_nonneg gravityPositive.le depthPositive.le)
      (mul_lt_mul_of_pos_left strict gravityPositive)
    rw [atRest] at wave
    linarith only [wave]
  · intro strict
    have wave := Real.sqrt_lt_sqrt (mul_nonneg gravityPositive.le sonicPositive.le)
      (mul_lt_mul_of_pos_left strict gravityPositive)
    rw [sonic_depth_wave waveNonnegative reservoir] at wave
    linarith only [wave]

/-- The shared shock speed and both Rankine–Hugoniot balances follow from
the signed shock curve and its squared coefficient. All quantities are
oriented into the receiver on one fixed axis. -/
theorem shock_balances_of_coefficient (gravity depth receivingDepth starVelocity receivingVelocity coefficient : ℝ)
    (jump : starVelocity - receivingVelocity = (depth - receivingDepth) * coefficient)
    (square : 2 * depth * receivingDepth * coefficient ^ 2 = gravity * (depth + receivingDepth)) :
    let speed := starVelocity + receivingDepth * coefficient
    speed = receivingVelocity + depth * coefficient ∧
      speed * (depth - receivingDepth) = depth * starVelocity - receivingDepth * receivingVelocity ∧
      speed * (depth * starVelocity - receivingDepth * receivingVelocity) =
        axialFlux gravity depth starVelocity - axialFlux gravity receivingDepth receivingVelocity := by
  let speed := starVelocity + receivingDepth * coefficient
  have ahead : speed = receivingVelocity + depth * coefficient := by
    dsimp only [speed]
    linear_combination jump
  have behindRelative : speed - starVelocity = receivingDepth * coefficient := by simp [speed]
  have aheadRelative : speed - receivingVelocity = depth * coefficient := by rw [ahead]; ring
  refine ⟨ahead, ?_, ?_⟩
  · dsimp only [speed]
    linear_combination -receivingDepth * jump
  · apply sub_eq_zero.mp
    calc
      _ = depth * starVelocity * (speed - starVelocity) -
          receivingDepth * receivingVelocity * (speed - receivingVelocity) -
          gravity * (depth ^ 2 - receivingDepth ^ 2) / 2 := by unfold axialFlux; ring
      _ = depth * receivingDepth * coefficient * (starVelocity - receivingVelocity) -
          gravity * (depth ^ 2 - receivingDepth ^ 2) / 2 := by rw [behindRelative, aheadRelative]; ring
      _ = 0 := by
        rw [jump]
        linear_combination ((depth - receivingDepth) / 2) * square

/-- The root of the hydrostatic rarefaction and shock curves satisfies both
conservative jump conditions with the same positive downstream speed. -/
theorem mouth_shock_balances {gravity depth receivingDepth reservoirWave receivingVelocity : ℝ}
    (gravityPositive : 0 < gravity) (receiverPositive : 0 < receivingDepth)
    (depthOrder : receivingDepth ≤ depth) (inward : 0 ≤ leftVelocity gravity reservoirWave depth)
    (root : leftVelocity gravity reservoirWave depth = rightVelocity gravity receivingDepth receivingVelocity depth) :
    let star := leftVelocity gravity reservoirWave depth
    let speed := star + rightShockIncrement gravity receivingDepth depth
    0 < speed ∧
      speed * (depth - receivingDepth) = depth * star - receivingDepth * receivingVelocity ∧
      speed * (depth * star - receivingDepth * receivingVelocity) =
        axialFlux gravity depth star - axialFlux gravity receivingDepth receivingVelocity := by
  have depthPositive := receiverPositive.trans_le depthOrder
  let argument := gravity * (1 / depth + 1 / receivingDepth) / 2
  have argumentPositive : 0 < argument := by dsimp [argument]; positivity
  let coefficient := Real.sqrt argument
  have squareRoot : coefficient ^ 2 = argument := Real.sq_sqrt argumentPositive.le
  have square : 2 * depth * receivingDepth * coefficient ^ 2 = gravity * (depth + receivingDepth) := by
    rw [squareRoot]
    dsimp [argument]
    field_simp [depthPositive.ne', receiverPositive.ne'] <;> ring
  have relative : rightShockIncrement gravity receivingDepth depth = receivingDepth * coefficient := by
    have radicand : gravity * ((receivingDepth + receivingDepth ^ 2 / depth) / 2) =
        receivingDepth ^ 2 * argument := by
      dsimp [argument]
      field_simp [depthPositive.ne', receiverPositive.ne'] <;> ring
    unfold rightShockIncrement
    rw [radicand, Real.sqrt_mul (sq_nonneg receivingDepth), Real.sqrt_sq receiverPositive.le]
  have jump : leftVelocity gravity reservoirWave depth - receivingVelocity =
      (depth - receivingDepth) * coefficient := by
    rw [root]
    dsimp only [rightVelocity, coefficient, argument]
    ring
  obtain ⟨_, mass, momentum⟩ := shock_balances_of_coefficient gravity depth receivingDepth
    (leftVelocity gravity reservoirWave depth) receivingVelocity coefficient jump square
  dsimp only
  rw [relative]
  exact ⟨add_pos_of_nonneg_of_pos inward (mul_pos receiverPositive (Real.sqrt_pos.2 argumentPositive)),
    mass, momentum⟩

theorem mouth_shock_speed_upper {gravity height depth receivingDepth reservoirWave : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (receiverPositive : 0 < receivingDepth)
    (depthOrder : receivingDepth ≤ depth) (aboveSonic : 4 * height / 9 ≤ depth)
    (waveNonnegative : 0 ≤ reservoirWave) (reservoir : reservoirWave ^ 2 = gravity * height) :
    leftVelocity gravity reservoirWave depth + rightShockIncrement gravity receivingDepth depth ≤
      4 * reservoirWave / 3 := by
  have wave := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left aboveSonic gravityNonnegative)
  rw [sonic_depth_wave waveNonnegative reservoir] at wave
  exact (downstream_shock_speed_bound gravityNonnegative receiverPositive depthOrder).1.trans
    (by linarith only [wave])

/-- A strict travel budget keeps this incoming shock short of a given
downstream cut throughout the support. -/
theorem mouth_shock_before_cut {gravity height depth receivingDepth reservoirWave time span distance : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (receiverPositive : 0 < receivingDepth)
    (depthOrder : receivingDepth ≤ depth) (aboveSonic : 4 * height / 9 ≤ depth)
    (waveNonnegative : 0 ≤ reservoirWave) (reservoir : reservoirWave ^ 2 = gravity * height)
    (timeNonnegative : 0 ≤ time) (withinSupport : time ≤ span)
    (travel : span * (4 * reservoirWave / 3) < distance) :
    time * (leftVelocity gravity reservoirWave depth + rightShockIncrement gravity receivingDepth depth) <
      distance := by
  have upper := mouth_shock_speed_upper gravityNonnegative receiverPositive depthOrder aboveSonic
    waveNonnegative reservoir
  calc
    _ ≤ time * (4 * reservoirWave / 3) := mul_le_mul_of_nonneg_left upper timeNonnegative
    _ ≤ span * (4 * reservoirWave / 3) := mul_le_mul_of_nonneg_right withinSupport (by positivity)
    _ < distance := travel

#print axioms mouth_star_existsUnique
#print axioms mouth_velocity_bounds
#print axioms shock_balances_of_coefficient
#print axioms mouth_shock_balances
#print axioms mouth_shock_speed_upper
#print axioms mouth_shock_before_cut

end GeoLean.Dynamics.WetRestReservoirStar
