import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! Local characteristic sampling and speed bounds for the wet horizontal
shallow-water Riemann branches. -/
namespace GeoLean.Dynamics.ShallowWaterRiemannWaves

open Set

/-- Sample a 2-rarefaction at the stationary mouth using its constant
invariant and the ordering of its tail and head. -/
theorem two_rarefaction_at_zero {wave velocity starWave starVelocity rightWave rightVelocity : ℝ}
    (characteristic : velocity + wave = 0)
    (invariant : velocity - 2 * wave = rightVelocity - 2 * rightWave)
    (starInvariant : starVelocity - 2 * starWave = rightVelocity - 2 * rightWave)
    (tail : starVelocity + starWave ≤ 0) (head : 0 ≤ rightVelocity + rightWave) :
    wave = (2 * rightWave - rightVelocity) / 3 ∧ velocity = -wave ∧
      starWave ≤ wave ∧ wave ≤ rightWave := by
  exact ⟨by linarith only [characteristic, invariant],
    by linarith only [characteristic],
    by linarith only [characteristic, invariant, starInvariant, tail],
    by linarith only [characteristic, invariant, head]⟩

noncomputable def shockFactor (gravity baseDepth starDepth : ℝ) : ℝ :=
  Real.sqrt (gravity * (1 / starDepth + 1 / baseDepth) / 2)

/-- In a compressive shock the two relative speeds lie on the respective
sides of the far and star gravity-wave speeds. The equality case includes
a vanishing jump. -/
theorem shock_offsets {gravity baseDepth starDepth : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (basePositive : 0 < baseDepth) (ordered : baseDepth ≤ starDepth) :
    Real.sqrt (gravity * baseDepth) ≤ starDepth * shockFactor gravity baseDepth starDepth ∧
      baseDepth * shockFactor gravity baseDepth starDepth ≤ Real.sqrt (gravity * starDepth) := by
  have starPositive := basePositive.trans_le ordered
  let argument := gravity * (1 / starDepth + 1 / baseDepth) / 2
  have largeArgument : gravity * ((starDepth + starDepth ^ 2 / baseDepth) / 2) =
      starDepth ^ 2 * argument := by
    dsimp [argument]
    field_simp [basePositive.ne', starPositive.ne'] <;> ring
  have smallArgument : gravity * ((baseDepth + baseDepth ^ 2 / starDepth) / 2) =
      baseDepth ^ 2 * argument := by
    dsimp [argument]
    field_simp [basePositive.ne', starPositive.ne'] <;> ring
  have largeRoot : starDepth * shockFactor gravity baseDepth starDepth =
      Real.sqrt (gravity * ((starDepth + starDepth ^ 2 / baseDepth) / 2)) := by
    change starDepth * Real.sqrt argument = _
    rw [largeArgument, Real.sqrt_mul (sq_nonneg starDepth), Real.sqrt_sq starPositive.le]
  have smallRoot : baseDepth * shockFactor gravity baseDepth starDepth =
      Real.sqrt (gravity * ((baseDepth + baseDepth ^ 2 / starDepth) / 2)) := by
    change baseDepth * Real.sqrt argument = _
    rw [smallArgument, Real.sqrt_mul (sq_nonneg baseDepth), Real.sqrt_sq basePositive.le]
  have large : starDepth ≤ starDepth ^ 2 / baseDepth :=
    (le_div_iff₀ basePositive).2
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_left ordered starPositive.le)
  have small : baseDepth ^ 2 / starDepth ≤ baseDepth :=
    (div_le_iff₀ starPositive).2
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_left ordered basePositive.le)
  rw [largeRoot, smallRoot]
  exact ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [large, ordered]) gravityNonnegative),
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [small, ordered]) gravityNonnegative)⟩

theorem one_shock_characteristic_bounds {gravity baseDepth starDepth baseVelocity starVelocity : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (basePositive : 0 < baseDepth) (ordered : baseDepth ≤ starDepth)
    (jump : starVelocity = baseVelocity - (starDepth - baseDepth) * shockFactor gravity baseDepth starDepth) :
    let speed := baseVelocity - starDepth * shockFactor gravity baseDepth starDepth
    starVelocity - Real.sqrt (gravity * starDepth) ≤ speed ∧
      speed ≤ baseVelocity - Real.sqrt (gravity * baseDepth) := by
  obtain ⟨lower, upper⟩ := shock_offsets gravityNonnegative basePositive ordered
  dsimp only
  refine ⟨?_, sub_le_sub_left lower _⟩
  rw [jump]
  nlinarith only [upper]

theorem two_shock_characteristic_bounds {gravity baseDepth starDepth baseVelocity starVelocity : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (basePositive : 0 < baseDepth) (ordered : baseDepth ≤ starDepth)
    (jump : starVelocity = baseVelocity + (starDepth - baseDepth) * shockFactor gravity baseDepth starDepth) :
    let speed := baseVelocity + starDepth * shockFactor gravity baseDepth starDepth
    baseVelocity + Real.sqrt (gravity * baseDepth) ≤ speed ∧
      speed ≤ starVelocity + Real.sqrt (gravity * starDepth) := by
  obtain ⟨lower, upper⟩ := shock_offsets gravityNonnegative basePositive ordered
  dsimp only
  refine ⟨add_le_add_left lower _, ?_⟩
  rw [jump]
  nlinarith only [upper]

theorem resting_left_one_shock_negative {gravity baseDepth starDepth : ℝ}
    (gravityPositive : 0 < gravity) (basePositive : 0 < baseDepth) (ordered : baseDepth ≤ starDepth) :
    0 - starDepth * shockFactor gravity baseDepth starDepth < 0 := by
  have starPositive := basePositive.trans_le ordered
  have factorPositive : 0 < shockFactor gravity baseDepth starDepth := by
    unfold shockFactor
    exact Real.sqrt_pos.2 (by positivity)
  linarith only [mul_pos starPositive factorPositive]

theorem speed_abs_le_of_characteristic_bounds {lower upper speed cap : ℝ}
    (inLower : lower ≤ speed) (inUpper : speed ≤ upper)
    (lowerBound : |lower| ≤ cap) (upperBound : |upper| ≤ cap) :
    |speed| ≤ cap := by
  exact abs_le.mpr ⟨(abs_le.mp lowerBound).1.trans inLower, inUpper.trans (abs_le.mp upperBound).2⟩

theorem one_shock_speed_abs_bound {gravity baseDepth starDepth baseVelocity starVelocity : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (basePositive : 0 < baseDepth) (ordered : baseDepth ≤ starDepth)
    (jump : starVelocity = baseVelocity - (starDepth - baseDepth) * shockFactor gravity baseDepth starDepth) :
    |baseVelocity - starDepth * shockFactor gravity baseDepth starDepth| ≤
      max (|baseVelocity| + Real.sqrt (gravity * baseDepth)) (|starVelocity| + Real.sqrt (gravity * starDepth)) := by
  obtain ⟨lower, upper⟩ := one_shock_characteristic_bounds gravityNonnegative basePositive ordered jump
  apply speed_abs_le_of_characteristic_bounds lower upper
  · have star := abs_sub starVelocity (Real.sqrt (gravity * starDepth))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at star
    exact star.trans (le_max_right _ _)
  · have base := abs_sub baseVelocity (Real.sqrt (gravity * baseDepth))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at base
    exact base.trans (le_max_left _ _)

theorem two_shock_speed_abs_bound {gravity baseDepth starDepth baseVelocity starVelocity : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (basePositive : 0 < baseDepth) (ordered : baseDepth ≤ starDepth)
    (jump : starVelocity = baseVelocity + (starDepth - baseDepth) * shockFactor gravity baseDepth starDepth) :
    |baseVelocity + starDepth * shockFactor gravity baseDepth starDepth| ≤
      max (|baseVelocity| + Real.sqrt (gravity * baseDepth)) (|starVelocity| + Real.sqrt (gravity * starDepth)) := by
  obtain ⟨lower, upper⟩ := two_shock_characteristic_bounds gravityNonnegative basePositive ordered jump
  apply speed_abs_le_of_characteristic_bounds lower upper
  · have base := abs_add_le baseVelocity (Real.sqrt (gravity * baseDepth))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at base
    exact base.trans (le_max_left _ _)
  · have star := abs_add_le starVelocity (Real.sqrt (gravity * starDepth))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at star
    exact star.trans (le_max_right _ _)

/-- Signed change measured from the base state, with the positive shock
and nonpositive rarefaction joined at equal depth. -/
noncomputable def waveCurve (gravity baseDepth starDepth : ℝ) : ℝ :=
  if starDepth ≤ baseDepth then
    2 * (Real.sqrt (gravity * starDepth) - Real.sqrt (gravity * baseDepth))
  else (starDepth - baseDepth) * shockFactor gravity baseDepth starDepth

/-- At a fixed positive trial depth, increasing the far-field depth
decreases the signed wave curve, including across the zero branch. -/
theorem wave_curve_antitone_base {gravity starDepth : ℝ}
    (gravityNonnegative : 0 ≤ gravity) (_starPositive : 0 < starDepth) :
    AntitoneOn (fun baseDepth => waveCurve gravity baseDepth starDepth) (Ioi 0) := by
  intro a ha b _hb ordered
  have aPositive : 0 < a := ha
  change waveCurve gravity b starDepth ≤ waveCurve gravity a starDepth
  unfold waveCurve
  by_cases left : starDepth ≤ a
  · rw [if_pos left, if_pos (left.trans ordered)]
    have root := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ordered gravityNonnegative)
    linarith only [root]
  · by_cases right : starDepth ≤ b
    · rw [if_neg left, if_pos right]
      have root := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left right gravityNonnegative)
      have rarefaction : 2 * (Real.sqrt (gravity * starDepth) - Real.sqrt (gravity * b)) ≤ 0 := by
        linarith only [root]
      have shock : 0 ≤ (starDepth - a) * shockFactor gravity a starDepth :=
        mul_nonneg (sub_nonneg.mpr (lt_of_not_ge left).le) (Real.sqrt_nonneg _)
      exact rarefaction.trans shock
    · rw [if_neg left, if_neg right]
      have inverse := div_le_div_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1) aPositive ordered
      have factor : shockFactor gravity b starDepth ≤ shockFactor gravity a starDepth := by
        unfold shockFactor
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add_left inverse _) gravityNonnegative) (by norm_num))
      calc
        _ ≤ (starDepth - a) * shockFactor gravity b starDepth :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left ordered _) (Real.sqrt_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left factor (sub_nonneg.mpr (lt_of_not_ge left).le)

#print axioms two_rarefaction_at_zero
#print axioms shock_offsets
#print axioms one_shock_characteristic_bounds
#print axioms two_shock_characteristic_bounds
#print axioms resting_left_one_shock_negative
#print axioms one_shock_speed_abs_bound
#print axioms two_shock_speed_abs_bound
#print axioms wave_curve_antitone_base

end GeoLean.Dynamics.ShallowWaterRiemannWaves
