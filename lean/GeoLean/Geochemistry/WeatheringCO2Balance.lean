import Mathlib.Tactic

/-!
# Weathering CO₂ balance: source-anchored algebraic consequences

The expressions below transcribe the idealized short- and medium-term
weathering-fluid balances printed in a 2021 Nature Geoscience article,
physical PDF page 8, equations (17), (18), (19), (20), and (21).
`carbonate`, `silicate`, and `sulfate` are the article's equivalent
concentrations per fluid volume; the CO₂ result is moles per fluid volume.

These theorems prove only the displayed algebraic substitutions. The source
balances, partition model, chemical composition, observational estimates,
kinetics, and their applicability are scientific premises, not Lean axioms
or consequences of this algebra.
-/

namespace GeoLean.Geochemistry.WeatheringCO2Balance

/-- Source equation (18): the sulfate-equivalent share of the two declared
cation sources, requiring a nonzero total when used in a theorem. -/
noncomputable def sulfateFraction (sulfate carbonate silicate : ℝ) : ℝ :=
  sulfate / (carbonate + silicate)

/-- Source equation (17), idealized short-term CO₂ produced or sequestered. -/
noncomputable def shortTermCO2 (sulfateShare carbonate silicate : ℝ) : ℝ :=
  sulfateShare * (1 / 2) * carbonate +
    (1 - sulfateShare) * (1 / 2) * carbonate -
    (1 - sulfateShare) * (carbonate + silicate)

/-- Source equations (17) and (18) imply its printed simplified equation (19). -/
theorem short_term_eq19 (sulfate carbonate silicate : ℝ)
    (nonzeroCations : carbonate + silicate ≠ 0) :
    shortTermCO2 (sulfateFraction sulfate carbonate silicate)
      carbonate silicate = sulfate - (1 / 2) * carbonate - silicate := by
  unfold shortTermCO2 sulfateFraction
  field_simp [nonzeroCations]
  ring

/-- Source equation (20), idealized medium-term CO₂ after the article's
stated carbonate-equilibration approximation. -/
noncomputable def mediumTermCO2 (sulfateShare carbonate silicate : ℝ) : ℝ :=
  sulfateShare * (1 / 2) * carbonate +
    (1 - sulfateShare) * (1 / 2) * carbonate -
    (1 / 2) * (1 - sulfateShare) * (carbonate + silicate)

/-- Source equations (18) and (20) imply its printed simplified equation (21). -/
theorem medium_term_eq21 (sulfate carbonate silicate : ℝ)
    (nonzeroCations : carbonate + silicate ≠ 0) :
    mediumTermCO2 (sulfateFraction sulfate carbonate silicate)
      carbonate silicate = (1 / 2) * (sulfate - silicate) := by
  unfold mediumTermCO2 sulfateFraction
  field_simp [nonzeroCations]
  ring

#print axioms short_term_eq19
#print axioms medium_term_eq21

end GeoLean.Geochemistry.WeatheringCO2Balance
