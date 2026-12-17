import Mathlib.Tactic

/-! GC040 pulse. Time in hours, depth in metres, area 3600 square metres.
The equal outlet and routing rates are one per hour, so channel depth
is numerically discharge in cubic metres per second. These algebraic
certificates presume the stated scalar comparison and sampling hypotheses.
They do not assert that an operational basin has these coefficients. -/

namespace GeoLean.Numerics.CatchmentPulse

def linearIn (s : ℝ) := (1-s)/10
def squareIn (s : ℝ) := (1-s)^2/10
def forcing (s i : ℝ) := 1/10 - i + s/4

/-- Soil starts half full. Both vector fields point in at the ends. -/
theorem wet_edges :
    0 ≤ linearIn 0 ∧ 0 ≤ squareIn 0 ∧
    linearIn (1/2) ≤ (1/2)/4 ∧ squareIn (1/2) ≤ (1/2)/4 := by
  norm_num [linearIn, squareIn]

theorem supply_bounds {s : ℝ} (a : 0 ≤ s) (b : s ≤ 1/2) :
    forcing s (linearIn s) ≤ 1/5 ∧ forcing s (squareIn s) ≤ 1/5 ∧ s/4 ≤ 1/8 := by
  unfold forcing linearIn squareIn
  refine ⟨by linarith, ?_, by linarith⟩
  nlinarith [sq_nonneg (s-1/2)]

def barrier (t : ℝ) := (t-t^2/4)/5

/-- For B' + B = forcing, this supplies the comparison inequality.
The upper bound is attained by the barrier at the end of the wet slab. -/
theorem wet_barrier {t f : ℝ} (a : 0 ≤ t) (b : t ≤ 1) (c : f ≤ 1/5) :
    HasDerivAt barrier ((1-t/2)/5) t ∧
    f ≤ (1-t/2)/5 + barrier t ∧ barrier t ≤ 3/20 := by
  constructor
  · unfold barrier
    convert (((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).pow 2).div_const 4)).div_const 5) using 1 <;> norm_num <;> ring
  · unfold barrier
    constructor <;> nlinarith [mul_nonneg a (sub_nonneg.mpr b), sq_nonneg (t-1)]

/-- Nonincreasing excess after the wet slab and in the channel
whenever the upstream rate is at most the barrier ceiling. -/
theorem dry_or_channel {input x : ℝ} (a : input ≤ 3/20) (b : 3/20 ≤ x) :
    input - x ≤ 0 := by linarith

def halfStep (x f : ℚ) := (x+f)/2

theorem wet_pair {f g : ℚ} (a : f ≤ 1/5) (b : g ≤ 1/5) :
    halfStep 0 f ≤ 1/10 ∧ halfStep (halfStep 0 f) g ≤ 3/20 := by
  unfold halfStep
  constructor <;> linarith

theorem retain {x f : ℚ} (a : x ≤ 3/20) (b : f ≤ 3/20) :
    halfStep x f ≤ 3/20 := by
  unfold halfStep
  linarith

/-- The coarse third-hour output is exactly the first-hour forcing.
Its candidate error is at least 0.05 even though each discrete
transfer balances. The continuous hourly mean needs its own bound. -/
theorem nominal_flip {meanQ : ℝ} (a : meanQ ≤ 3/20) :
    forcing (1/2) (linearIn (1/2)) < 19/100 ∧
    19/100 < forcing (1/2) (squareIn (1/2)) ∧
    1/20 ≤ forcing (1/2) (squareIn (1/2)) - meanQ ∧ meanQ < 19/100 := by
  unfold forcing linearIn squareIn
  exact ⟨by norm_num, by norm_num, by linarith, by linarith⟩

theorem timing_gap :
    (4500 : ℚ) - 901 < 3600 ∧ (4500 : ℚ) - 900 = 3600 := by norm_num

end GeoLean.Numerics.CatchmentPulse
