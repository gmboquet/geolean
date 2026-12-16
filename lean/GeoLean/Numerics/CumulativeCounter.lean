import Mathlib.Tactic

/-! Exact and bounded increments from a cumulative counter with a common affine response. -/

namespace GeoLean.Numerics.CumulativeCounter

theorem shared_offset_cancels
    {opening closing rawOpening rawClosing gain offset errorOpening errorClosing : ℝ}
    (openingLaw : opening = gain * rawOpening + offset + errorOpening)
    (closingLaw : closing = gain * rawClosing + offset + errorClosing) :
    closing - opening = gain * (rawClosing - rawOpening) + errorClosing - errorOpening := by
  rw [openingLaw, closingLaw]
  ring

theorem increment_band
    {rawOpening rawClosing gain gainLower gainUpper errorOpening errorClosing : ℝ}
    {openingLower openingUpper closingLower closingUpper : ℝ}
    (ordered : rawOpening ≤ rawClosing)
    (gainBand : gainLower ≤ gain ∧ gain ≤ gainUpper)
    (openingBand : openingLower ≤ errorOpening ∧ errorOpening ≤ openingUpper)
    (closingBand : closingLower ≤ errorClosing ∧ errorClosing ≤ closingUpper) :
    gainLower * (rawClosing - rawOpening) + closingLower - openingUpper ≤
        gain * (rawClosing - rawOpening) + errorClosing - errorOpening ∧
      gain * (rawClosing - rawOpening) + errorClosing - errorOpening ≤
        gainUpper * (rawClosing - rawOpening) + closingUpper - openingLower := by
  have incrementNonnegative := sub_nonneg.mpr ordered
  exact ⟨sub_le_sub (add_le_add (mul_le_mul_of_nonneg_right gainBand.1 incrementNonnegative) closingBand.1)
      openingBand.2,
    sub_le_sub (add_le_add (mul_le_mul_of_nonneg_right gainBand.2 incrementNonnegative) closingBand.2)
      openingBand.1⟩

theorem endpoint_clock_error
    {target sampled rate separation clockBound : ℝ}
    (rateNonnegative : 0 ≤ rate)
    (rateBound : |target - sampled| ≤ rate * separation)
    (withinClockBound : separation ≤ clockBound) :
    -(rate * clockBound) ≤ target - sampled ∧ target - sampled ≤ rate * clockBound :=
  abs_le.mp (rateBound.trans (mul_le_mul_of_nonneg_left withinClockBound rateNonnegative))

theorem physical_nonnegative_band {lower upper volume : ℝ}
    (physical : 0 ≤ volume)
    (band : lower ≤ volume ∧ volume ≤ upper) :
    max 0 lower ≤ volume ∧ volume ≤ upper :=
  ⟨max_le physical band.1, band.2⟩

end GeoLean.Numerics.CumulativeCounter
