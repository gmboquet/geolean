import Mathlib.Tactic

/-!
Catchment conditions, in metres of liquid equivalent, seconds and SI rates.
These statements concern prescribed partitions and boundary support.
The physical applicability of a supplied schedule remains a field question.
-/
namespace GeoLean.Numerics.CatchmentConditions

def pack (x h f p melt loss : ℚ) := x + h * (f * p - melt - loss)
def liquid (f p melt : ℚ) := (1 - f) * p + melt

theorem water (x h f p melt loss : ℚ) :
    pack x h f p melt loss - x + h * (liquid f p melt + loss) = h * p := by
  unfold pack liquid
  ring

theorem sufficient_supply {x h f p melt loss : ℚ}
    (duration : 0 ≤ h) (fraction : 0 ≤ f) (rain : 0 ≤ p)
    (available : h * (melt + loss) ≤ x) :
    0 ≤ pack x h f p melt loss := by
  unfold pack
  linarith [mul_nonneg duration (mul_nonneg fraction rain)]

/-- Bound a product, including the error interaction. Exchange f and
1-f to bound liquid instead of solid precipitation. -/
theorem phase_error {f f' p p' df dp : ℚ}
    (fraction : 0 ≤ f) (rain : 0 ≤ p)
    (phase : |f' - f| ≤ df) (amount : |p' - p| ≤ dp) :
    |f' * p' - f * p| ≤ f * dp + df * (p + dp) := by
  have hp : |p'| ≤ p + dp := by
    have b := abs_add_le p (p' - p)
    rw [abs_of_nonneg rain, show p + (p' - p) = p' by ring] at b
    exact b.trans (add_le_add le_rfl amount)
  rw [show f' * p' - f * p = f * (p' - p) + (f' - f) * p' by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg fraction]
  exact add_le_add (mul_le_mul_of_nonneg_left amount fraction)
    (mul_le_mul phase hp (abs_nonneg _) ((abs_nonneg _).trans phase))

/-- Two different fixed tailwater levels give distinct release rates for
one reach with the same free-flow coefficient and vertical reference. -/
def release (rate free level stop : ℚ) := rate * ((stop - level) / (stop - free))

theorem slower {rate free low high stop : ℚ} (r : 0 < rate)
    (a : free ≤ low) (b : low < high) (c : high < stop) :
    0 < release rate free high stop ∧
    release rate free high stop < release rate free low stop := by
  have h : 0 < stop - free := by linarith
  unfold release
  exact ⟨mul_pos r (div_pos (sub_pos.mpr c) h),
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith) h) r⟩

/-- An end-of-hour impulse affects the next state. Adding it to the
outlet integral of the preceding hour would double count it. -/
theorem closing (opening influx discharge bypass upstream side managed draw seep : ℚ) :
    let before := opening + influx - discharge - bypass
    let after := before + (upstream + side) + managed - (draw + seep)
    after - opening + discharge + bypass + draw + seep = influx + upstream + side + managed := by
  dsimp
  ring

end GeoLean.Numerics.CatchmentConditions
