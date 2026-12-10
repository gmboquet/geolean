import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Competing hydrocarbon cracking channels and the sulfur budget for thiadiamondoid proxies in
oils.
-/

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

namespace GeoLean.Geochemistry.XiaoMolecularDerivations

/-- Table 2 of Wei et al. (2012), p. 61, in printed sample order, ppm per mass
of oil. Columns are (low-volatility sum, total). Uncertain TSR designations
do not belong to either conventional comparison group. -/
private def unaltered : List (ℕ × ℕ) :=
  [(16,98), (14,71), (7,41), (22,120), (16,82), (0,0), (0,0), (2,4), (2,4),
   (0,2), (14,35), (17,49), (14,29), (27,44)]
private def altered : List (ℕ × ℕ) :=
  [(60,237), (58,241), (43,180), (296,1527), (149,739), (685,1745), (203,300),
   (166,222), (199,312)]
private def uncertain : List (ℕ × ℕ) := [(61,334), (41,195), (0,5), (83,241), (20,58)]

theorem thiadiamondoid_table2 :
    (∀ p ∈ unaltered, p.1 ≤ 27 ∧ p.2 ≤ 120) ∧
    (∀ p ∈ altered, 43 ≤ p.1 ∧ 180 ≤ p.2) ∧
    (uncertain.filter (fun p => decide (30 < p.1 ∧ 150 < p.2))).length = 3 := by
  decide

/-- Sulfur inventory for the retained proxy, in moles of sulfur atoms, on one
control mass. Converting a sulfate-S consumption extent to destruction-corrected
proxy production requires an independently calibrated sulfur yield. The amount
lost/exported and the initial non-TSR background are both explicit. -/
theorem thiadiamondoid_sulfur_budget {initial measured loss other extent : ℝ}
    (otherNonnegative : 0 ≤ other) (lossNonnegative : 0 ≤ loss)
    (sulfurBalance : initial + extent = measured + loss + other) :
    measured - initial ≤ extent := by linarith

#print axioms thiadiamondoid_table2
#print axioms thiadiamondoid_sulfur_budget

end GeoLean.Geochemistry.XiaoMolecularDerivations
