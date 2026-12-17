import Mathlib.Tactic

namespace GeoLean.Numerics.DocumentedSupport

/-- Attribution is revised once per receipt. Total listed flows are unchanged. -/
theorem relabel (externalFlow internalFlow receipt : ℚ) :
    externalFlow + receipt + (internalFlow - receipt) = externalFlow + internalFlow := by
  ring

/-- Allocation can change both subtotals even when both revised nets vanish. -/
theorem nets (m e : ℚ) (hm : 0 < m) (he : 0 < e) :
    -m + m = 0 ∧ -e + e = 0 ∧ m ≠ 0 ∧ e ≠ 0 :=
  ⟨neg_add_cancel _, neg_add_cancel _, ne_of_gt hm, ne_of_gt he⟩

/-- The absolute inward and outward ledger entries cannot be recovered from a net. -/
theorem nonunique (net a b : ℚ) (h : a ≠ b) :
    (net + a) - a = (net + b) - b ∧ net + a ≠ net + b := by
  constructor
  · ring
  · exact fun eq => h (add_left_cancel eq)

/-- Residual changes sign relative to the reclassified amount. -/
theorem residual (observed externalFlow receipt : ℚ) :
    (observed - (externalFlow + receipt)) - (observed - externalFlow) = -receipt := by
  ring

end GeoLean.Numerics.DocumentedSupport
