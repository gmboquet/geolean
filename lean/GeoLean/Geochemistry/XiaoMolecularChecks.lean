import GeoLean.Geochemistry.MolecularKinetics

/-! Selected elementary kinetics and proxy constraints for the Xiao corpus. -/

namespace GeoLean.Geochemistry.XiaoMolecularChecks

/-- Chapter 11 of Xiao (2001). For two irreversible first-order
    channels with constant rates, the integrated product of each channel
    is its share of the common reacted amount. Feed and product amounts
    use the same conserved basis. -/
theorem competing_cracking_channels {feed firstRate secondRate time : ℝ}
    (feedNonnegative : 0 ≤ feed) (firstNonnegative : 0 ≤ firstRate)
    (secondNonnegative : 0 ≤ secondRate) (positiveTotal : 0 < firstRate + secondRate)
    (timeNonnegative : 0 ≤ time) :
    let remaining := feed * Real.exp (-(firstRate + secondRate) * time)
    let firstProduct := firstRate / (firstRate + secondRate) * (feed - remaining)
    let secondProduct := secondRate / (firstRate + secondRate) * (feed - remaining)
    0 ≤ firstProduct ∧ 0 ≤ secondProduct ∧ remaining + firstProduct + secondProduct = feed ∧
      secondRate * firstProduct = firstRate * secondProduct := by
  dsimp only
  have exponent : -(firstRate + secondRate) * time ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr positiveTotal.le) timeNonnegative
  have retained : Real.exp (-(firstRate + secondRate) * time) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr exponent
  have reacted : 0 ≤ feed - feed * Real.exp (-(firstRate + secondRate) * time) := by
    have bound := mul_le_mul_of_nonneg_left retained feedNonnegative
    linarith
  refine ⟨mul_nonneg (div_nonneg firstNonnegative positiveTotal.le) reacted,
    mul_nonneg (div_nonneg secondNonnegative positiveTotal.le) reacted, ?_, ?_⟩
  · field_simp
    ring
  · ring

/-- Wei et al. (2012). A proxy response proportional to reaction extent
    with an independently bounded positive net yield gives a conditional
    enclosure of extent. Calibrated yield includes any preservation and
    dilution correction on the declared sample basis. -/
theorem extent_bounds_from_proxy {observed extent yield lowerYield upperYield : ℝ}
    (extentNonnegative : 0 ≤ extent) (positiveLower : 0 < lowerYield)
    (lower : lowerYield ≤ yield) (upper : yield ≤ upperYield)
    (proxy : observed = yield * extent) :
    observed / upperYield ≤ extent ∧ extent ≤ observed / lowerYield := by
  constructor
  · apply (div_le_iff₀ (positiveLower.trans_le (lower.trans upper))).mpr
    rw [proxy, mul_comm extent]
    exact mul_le_mul_of_nonneg_right upper extentNonnegative
  · apply (le_div_iff₀ positiveLower).mpr
    rw [proxy, mul_comm extent]
    exact mul_le_mul_of_nonneg_right lower extentNonnegative

end GeoLean.Geochemistry.XiaoMolecularChecks
