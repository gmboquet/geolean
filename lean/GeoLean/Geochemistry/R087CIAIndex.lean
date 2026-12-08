import Mathlib.Tactic

/-!
# R087 chemical index of alteration, printed Methods equation (1)

The paper's physical PDF page 11 defines CIA as 100 times molar Al₂O₃ divided
by the sum of molar Al₂O₃, silicate-derived CaO*, Na₂O, and K₂O. These
theorems establish range and common-unit scaling for that printed expression.
The physical source of each oxide measurement, the CaO* correction, and the
regression from CIA to temperature are separate scientific obligations.
-/

namespace GeoLean.Geochemistry.R087CIAIndex

noncomputable def cia (alumina silicateCalcium sodium potassium : ℝ) : ℝ :=
  100 * alumina / (alumina + silicateCalcium + sodium + potassium)

theorem cia_nonnegative
    (alumina silicateCalcium sodium potassium : ℝ)
    (aluminaNonnegative : 0 ≤ alumina)
    (totalPositive : 0 < alumina + silicateCalcium + sodium + potassium) :
    0 ≤ cia alumina silicateCalcium sodium potassium := by
  unfold cia
  positivity

theorem cia_at_most_100
    (alumina silicateCalcium sodium potassium : ℝ)
    (calciumNonnegative : 0 ≤ silicateCalcium)
    (sodiumNonnegative : 0 ≤ sodium)
    (potassiumNonnegative : 0 ≤ potassium)
    (totalPositive : 0 < alumina + silicateCalcium + sodium + potassium) :
    cia alumina silicateCalcium sodium potassium ≤ 100 := by
  unfold cia
  apply (div_le_iff₀ totalPositive).2
  nlinarith

theorem cia_common_molar_unit_invariant
    (alumina silicateCalcium sodium potassium scale : ℝ)
    (scaleNonzero : scale ≠ 0)
    (totalNonzero : alumina + silicateCalcium + sodium + potassium ≠ 0) :
    cia (scale * alumina) (scale * silicateCalcium)
      (scale * sodium) (scale * potassium) =
    cia alumina silicateCalcium sodium potassium := by
  unfold cia
  have scaledTotal :
      scale * alumina + scale * silicateCalcium +
        scale * sodium + scale * potassium =
      scale * (alumina + silicateCalcium + sodium + potassium) := by ring
  rw [scaledTotal]
  field_simp [scaleNonzero, totalNonzero]

#print axioms cia_nonnegative
#print axioms cia_at_most_100
#print axioms cia_common_molar_unit_invariant

end GeoLean.Geochemistry.R087CIAIndex
