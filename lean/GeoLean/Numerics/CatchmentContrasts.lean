import Mathlib.Tactic

/-! Local, matched-input physical contrasts. All quantities are rational.
The stock and weather operands must be the same on the two sides.
Independent measurement errors and actual rainfall are outside this file. -/
namespace GeoLean.Numerics.CatchmentContrasts

theorem square_loss (x : ℚ) : x - x*x = x*(1-x) := by ring

theorem response_range {x : ℚ} (a : 0 ≤ x) (b : x ≤ 1) :
    0 ≤ x*(1-x) ∧ x*(1-x) ≤ 1/4 := by
  exact ⟨mul_nonneg a (sub_nonneg.mpr b), by nlinarith [sq_nonneg (x - 1/2)]⟩

/-- Changes in soil and fast entry cancel for the same throughfall. -/
theorem complementary (w s : ℚ) :
    let parent := w*(1-s)
    let revised := w*(1-s)*(1-s)
    parent-revised = w*s*(1-s) ∧ (w-revised)-(w-parent) = w*s*(1-s) := by
  dsimp
  constructor <;> ring

/-- Common initial saturation, incoming liquid, drainage and potential ET.
The first step retains exactly the amount of avoided evaporation. -/
theorem drydown (x h p s incoming drain : ℚ) :
    (x + h*(incoming - p*s*s - drain)) - (x + h*(incoming - p*s - drain))
      = h*p*s*(1-s) := by ring

/-- At a fixed reach volume v both transfers remain nonnegative for an
admissible parent step. The difference stays in the channel. -/
theorem routing {h k z v : ℚ} (hv : 0 ≤ v) (hu : z ≤ 1)
    (step : 0 ≤ h*k*z) (stable : h*k*z ≤ 1) :
    0 ≤ v - h*k*z*v ∧ v - h*k*z*v ≤ v - h*k*z*z*v ∧
    (v - h*k*z*z*v) - (v - h*k*z*v) = h*k*v*z*(1-z) := by
  have a := mul_le_mul_of_nonneg_right stable hv
  have b := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right step hu) hv
  exact ⟨by linarith, by linarith, by ring⟩

/-- A strict gap after adding both simultaneous error budgets separates
responses. Equality still permits a common observation. -/
theorem distinguish {a b ea eb measured : ℚ}
    (gap : ea + eb < a - b) (fit : |a - measured| ≤ ea) :
    ¬ |b - measured| ≤ eb := by
  intro other
  linarith [(abs_le.mp fit).2, (abs_le.mp other).1]

/-- Two stage probes cannot establish monotonicity on the reach. -/
def deceptive (z : ℚ) := z - 3*z*(z-1)*(z-1/2)

theorem passes_probes_but_negative :
    deceptive 1 = 1 ∧ deceptive (1/2) = 1/2 ∧ deceptive (1/10) < 0 := by
  norm_num [deceptive]

end GeoLean.Numerics.CatchmentContrasts
