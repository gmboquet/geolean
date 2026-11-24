import HabR01AssayAlignment

namespace GeoLean.HabR01AssayControl

open GeoLean.HAB.R01.AssayAlignment GeoLean.HabR01AssayFixture

def changedTaxon : SamplePair :=
  { samples with species := { samples.species with analyte := "foreign taxon" } }

theorem identity_change_preserves_support_and_originals :
    changedTaxon.species.support = samples.species.support ∧
    selectedDigests selection changedTaxon = selectedDigests selection samples ∧
    changedTaxon.toxin = samples.toxin := by
  exact ⟨rfl, rfl, rfl⟩

theorem foreign_taxon_at_same_support_is_refused : accepts selection changedTaxon = false := by
  decide +kernel

#print axioms identity_change_preserves_support_and_originals
#print axioms foreign_taxon_at_same_support_is_refused

end GeoLean.HabR01AssayControl
