import Mathlib.Tactic

namespace GeoLean.Numerics.GlacialStores

/-- Apply separately to each origin. The two internal transfers cancel. -/
theorem stores (active retained fresh imported moved deposited outflow : ℚ) :
    (active + fresh + imported + moved - outflow - deposited) +
      (retained - moved + deposited) + outflow =
      active + retained + fresh + imported := by ring

theorem passive_bound {s q : ℚ} (hs : 0 ≤ s) (hl : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ s*q ∧ s*q ≤ s := by
  exact ⟨mul_nonneg hs hl, mul_le_of_le_one_right hs hu⟩

theorem outflow_alias (s f shift capacity : ℚ) :
    min capacity (s+f) = min capacity ((s-shift)+(f+shift)) := by
  have eq : (s-shift)+(f+shift) = s+f := by ring
  rw [eq]

/-- Measuring initial and final stores, import and export fixes the total
fresh mass. It cannot apportion abrasion and plucked blocks. -/
theorem independent_inventory {a b incoming outgoing x y : ℚ}
    (hx : a + incoming + x = outgoing + b)
    (hy : a + incoming + y = outgoing + b) : x = y := by linarith

theorem changed_origin :
    (100+200 : ℚ) = 150+150 ∧
    (200 * (100 / 300) : ℚ) < 200 * (150 / 300) ∧
    (1/5000 * 100 + 1/25 : ℚ) * 2500 = 150 ∧
    (1/2500 * 100 : ℚ) * 2500 = 100 := by norm_num

/-- A larger water pressure pushes the two constitutive terms in
opposite directions while both contacts remain compressive. -/
theorem opposite {normal shear support p q k : ℚ} (h : p ≤ q) (hk : 0 ≤ k) :
    k*(normal-q) ≤ k*(normal-p) ∧ shear+p-support ≤ shear+q-support := by
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hk, by linarith⟩

end GeoLean.Numerics.GlacialStores
