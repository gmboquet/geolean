import GeoLean.Numerics.VolumeFractionProjection
import Mathlib.Tactic

/-! Datum-referenced storage for reviewed uniform specific yield. -/

namespace GeoLean.Numerics.UniformYieldStorage

/-- Invert the same constitutive equation used in the native head conversion. -/
theorem storage_eq_yield_mul_head_change {head datum storage specificYield : ℝ}
    (positive : 0 < specificYield)
    (law : head = datum + storage / specificYield) :
    storage = specificYield * (head - datum) := by
  rw [law]
  field_simp [positive.ne'] <;> ring

/-- The storage enclosure holds on a whole head band above its zero-storage datum. -/
theorem storage_band {head datum specificYield headLower headUpper yieldLower yieldUpper : ℝ}
    (aboveDatum : datum ≤ headLower)
    (headBand : headLower ≤ head ∧ head ≤ headUpper)
    (yieldNonnegative : 0 ≤ yieldLower)
    (yieldBand : yieldLower ≤ specificYield ∧ specificYield ≤ yieldUpper) :
    yieldLower * (headLower - datum) ≤ specificYield * (head - datum) ∧
      specificYield * (head - datum) ≤ yieldUpper * (headUpper - datum) := by
  have nonnegative := yieldNonnegative.trans yieldBand.1
  have depthNonnegative := sub_nonneg.mpr (aboveDatum.trans headBand.1)
  exact ⟨mul_le_mul yieldBand.1 (sub_le_sub_right headBand.1 _) (sub_nonneg.mpr aboveDatum) nonnegative,
    mul_le_mul yieldBand.2 (sub_le_sub_right headBand.2 _) depthNonnegative (nonnegative.trans yieldBand.2)⟩

end GeoLean.Numerics.UniformYieldStorage
