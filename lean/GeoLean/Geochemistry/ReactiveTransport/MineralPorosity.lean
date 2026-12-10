import Mathlib.Tactic

/-! # Mineral volumes and porosity on a fixed bulk support -/

namespace GeoLean.Geochemistry.ReactiveReservoirBalance

/-- Pore fraction in a fixed bulk volume, using solid volume on that same
    support. Fluid saturation and fluid composition are separate quantities. -/
def poreFraction (bulk solid : ℚ) : ℚ :=
  1 - solid / bulk

/-- At fixed bulk volume and molar volumes, the balance of dissolved calcite
    and precipitated anhydrite determines the sign of the pore change. -/
theorem pore_loss_iff_cement_exceeds_dissolution
    (bulk initialSolid calciteVolume anhydriteVolume dissolved precipitated : ℚ)
    (positiveBulk : 0 < bulk) :
    poreFraction bulk (initialSolid - calciteVolume * dissolved + anhydriteVolume * precipitated) <
        poreFraction bulk initialSolid ↔
      calciteVolume * dissolved < anhydriteVolume * precipitated := by
  unfold poreFraction
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right positiveBulk]
  constructor <;> intro h <;> linarith

#print axioms pore_loss_iff_cement_exceeds_dissolution

end GeoLean.Geochemistry.ReactiveReservoirBalance

namespace GeoLean.Geochemistry.XiaoTransportChecks

open GeoLean.Geochemistry.ReactiveReservoirBalance (poreFraction)

/-- At fixed bulk volume, replacement pore gain compares the combined
volume of two consumed calcites with one produced dolomite. -/
theorem replacement_opens_pores_iff {bulk calciteVolume dolomiteVolume extent solid : ℚ}
    (bulkPositive : 0 < bulk) (extentPositive : 0 < extent) :
    poreFraction bulk solid <
      poreFraction bulk (solid - 2 * calciteVolume * extent + dolomiteVolume * extent) ↔
      dolomiteVolume < 2 * calciteVolume := by
  unfold poreFraction
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right bulkPositive]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_right _ extentPositive.le
    linarith
  · intro h
    have scaled := mul_lt_mul_of_pos_right h extentPositive
    linarith

/-- The accreted sediment increment and the original layer contribute
their pore volumes on the same bulk-volume basis. -/
theorem deposition_mixes_pore_volume {oldVolume newVolume oldPorosity newPorosity lower upper : ℝ}
    (oldNonnegative : 0 ≤ oldVolume) (newNonnegative : 0 ≤ newVolume)
    (totalPositive : 0 < oldVolume + newVolume)
    (oldRange : lower ≤ oldPorosity ∧ oldPorosity ≤ upper)
    (newRange : lower ≤ newPorosity ∧ newPorosity ≤ upper) :
    let joined := (oldVolume * oldPorosity + newVolume * newPorosity) / (oldVolume + newVolume)
    lower ≤ joined ∧ joined ≤ upper := by
  dsimp only
  constructor
  · apply (le_div_iff₀ totalPositive).mpr
    nlinarith [mul_le_mul_of_nonneg_left oldRange.1 oldNonnegative,
      mul_le_mul_of_nonneg_left newRange.1 newNonnegative]
  · apply (div_le_iff₀ totalPositive).mpr
    nlinarith [mul_le_mul_of_nonneg_left oldRange.2 oldNonnegative,
      mul_le_mul_of_nonneg_left newRange.2 newNonnegative]

/-- Use the chapter's fixed-support mineral-volume relation to propagate
a solid-volume approximation error to porosity. -/
theorem mineral_volume_error_bounds_porosity {bulk solid computed radius : ℚ}
    (bulkPositive : 0 < bulk) (solidBound : |solid - computed| ≤ radius) :
    |poreFraction bulk computed - poreFraction bulk solid| ≤ radius / bulk := by
  have difference : poreFraction bulk computed - poreFraction bulk solid =
      (solid - computed) / bulk := by
    unfold poreFraction
    rw [sub_div]
    ring
  rw [difference, abs_div, abs_of_pos bulkPositive]
  exact div_le_div_of_nonneg_right solidBound bulkPositive.le

end GeoLean.Geochemistry.XiaoTransportChecks
