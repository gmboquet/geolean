import GeoLean.Dynamics.SignedLinearDiscrepancy

/-! Signed scaling and symmetric error on a reflected effect interval. -/
namespace GeoLean.Numerics.SignedIntervalScale

/-- Scaling by an interval of nonnegative coefficients chooses each factor
endpoint by the sign of the corresponding value endpoint. -/
theorem product_bound
    {scaleLower scaleUpper scale valueLower valueUpper value : ℝ}
    (scaleNonnegative : 0 ≤ scaleLower)
    (scaleFloor : scaleLower ≤ scale) (scaleCeiling : scale ≤ scaleUpper)
    (valueFloor : valueLower ≤ value) (valueCeiling : value ≤ valueUpper) :
    (if valueLower < 0 then scaleUpper else scaleLower) * valueLower ≤ scale * value ∧
      scale * value ≤ (if valueUpper < 0 then scaleLower else scaleUpper) * valueUpper := by
  have scaleOrder := scaleFloor.trans scaleCeiling
  have bounds := GeoLean.Dynamics.SignedLinearDiscrepancy.nonnegative_weight_product_bound
    scaleNonnegative scaleFloor scaleCeiling valueFloor valueCeiling
  constructor
  · by_cases negative : valueLower < 0
    · rw [if_pos negative]
      simpa only [min_eq_right (mul_le_mul_of_nonpos_right scaleOrder negative.le)] using bounds.1
    · rw [if_neg negative]
      simpa only [min_eq_left (mul_le_mul_of_nonneg_right scaleOrder (le_of_not_gt negative))]
        using bounds.1
  · by_cases negative : valueUpper < 0
    · rw [if_pos negative]
      simpa only [max_eq_left (mul_le_mul_of_nonpos_right scaleOrder negative.le)] using bounds.2
    · rw [if_neg negative]
      simpa only [max_eq_right (mul_le_mul_of_nonneg_right scaleOrder (le_of_not_gt negative))]
        using bounds.2

/-- Negating the product swaps the active endpoints. A signed additive
error enlarges the reflected interval by its absolute bound on both sides. -/
theorem negated_product_widened
    {scaleLower scaleUpper scale valueLower valueUpper value error radius : ℝ}
    (scaleNonnegative : 0 ≤ scaleLower)
    (scaleFloor : scaleLower ≤ scale) (scaleCeiling : scale ≤ scaleUpper)
    (valueFloor : valueLower ≤ value) (valueCeiling : value ≤ valueUpper)
    (errorBound : |error| ≤ radius) :
    -((if valueUpper < 0 then scaleLower else scaleUpper) * valueUpper) - radius ≤
      -(scale * value) + error ∧
    -(scale * value) + error ≤
      -((if valueLower < 0 then scaleUpper else scaleLower) * valueLower) + radius := by
  obtain ⟨lower, upper⟩ := product_bound scaleNonnegative scaleFloor scaleCeiling valueFloor valueCeiling
  obtain ⟨errorLower, errorUpper⟩ := abs_le.mp errorBound
  constructor
  · simpa only [sub_eq_add_neg] using add_le_add (neg_le_neg upper) errorLower
  · exact add_le_add (neg_le_neg lower) errorUpper


/-- A positive uncertain denominator reverses the endpoint order when
dividing a nonnegative uncertain numerator. -/
theorem quotient_bound
    {numeratorLower numerator numeratorUpper denominatorLower denominator denominatorUpper : ℝ}
    (numeratorNonnegative : 0 ≤ numeratorLower)
    (numeratorFloor : numeratorLower ≤ numerator) (numeratorCeiling : numerator ≤ numeratorUpper)
    (denominatorPositive : 0 < denominatorLower)
    (denominatorFloor : denominatorLower ≤ denominator) (denominatorCeiling : denominator ≤ denominatorUpper) :
    numeratorLower / denominatorUpper ≤ numerator / denominator ∧
      numerator / denominator ≤ numeratorUpper / denominatorLower := by
  have positive := denominatorPositive.trans_le denominatorFloor
  constructor
  · exact (div_le_div_of_nonneg_left numeratorNonnegative positive denominatorCeiling).trans
      (div_le_div_of_nonneg_right numeratorFloor positive.le)
  · exact (div_le_div_of_nonneg_right numeratorCeiling positive.le).trans
      (div_le_div_of_nonneg_left (numeratorNonnegative.trans (numeratorFloor.trans numeratorCeiling))
        denominatorPositive denominatorFloor)

/-- Balanced transfer adds the signed amount to the recipient and subtracts
it from the donor. The same signed interval must be used on both sides. -/
theorem transfer_endpoints
    {donorLow donor donorHigh recipientLow recipient recipientHigh amountLow amount amountHigh : ℝ}
    (donorBounds : donorLow ≤ donor ∧ donor ≤ donorHigh)
    (recipientBounds : recipientLow ≤ recipient ∧ recipient ≤ recipientHigh)
    (amountBounds : amountLow ≤ amount ∧ amount ≤ amountHigh) :
    (donorLow - amountHigh ≤ donor - amount ∧ donor - amount ≤ donorHigh - amountLow) ∧
      (recipientLow + amountLow ≤ recipient + amount ∧ recipient + amount ≤ recipientHigh + amountHigh) :=
  ⟨⟨sub_le_sub donorBounds.1 amountBounds.2, sub_le_sub donorBounds.2 amountBounds.1⟩,
    ⟨add_le_add recipientBounds.1 amountBounds.1, add_le_add recipientBounds.2 amountBounds.2⟩⟩

end GeoLean.Numerics.SignedIntervalScale
