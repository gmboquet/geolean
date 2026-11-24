import OilR02FractureTransmission

/-! Change only the fracture normal permeability. The independently selected
changed face remains valid and now requires a distinct pressure/flux report. -/
namespace GeoLean.OilR02FractureControl

open GeoLean.Oil.R02.FractureTransmission GeoLean.OilR02FractureFixture

def changed : Face := { original with fracturePermeability := 1 / 2 }
def changedReport : Report := ⟨5, -5, 31 / 2, 13⟩

theorem changed_original_has_exact_new_rates :
    accepts changed changed pressure changedReport = true := by decide +kernel

theorem stale_report_refused_under_changed_permeability :
    accepts changed changed pressure report = false := by decide +kernel

theorem changed_face_refused_against_original_selection :
    accepts original changed pressure report = false := by decide +kernel

#print axioms changed_original_has_exact_new_rates
#print axioms stale_report_refused_under_changed_permeability
#print axioms changed_face_refused_against_original_selection

end GeoLean.OilR02FractureControl
