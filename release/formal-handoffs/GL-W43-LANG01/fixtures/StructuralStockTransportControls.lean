import GeoLean.Validation.StructuralStockTransport

namespace StructuralStockTransportControls

open GeoLean.Validation.StructuralStockTransport

def reference : Band := ⟨20798 / 3267, 20798 / 3267, le_rfl⟩
def observed : Band := ⟨6014707 / 980100, 6464093 / 980100, by norm_num⟩
def intended : Band := ⟨28165983 / 4512500, 1599403 / 237500, by norm_num⟩
def mechanisms : List Band := [⟨0, 1 / 20, by norm_num⟩, ⟨-1 / 20, 1 / 10, by norm_num⟩]
def reported : Band := projected reference observed intended mechanisms

theorem original_report_endpoints :
    (reported.lower, reported.upper) = (263704177133 / 44227012500, 16558555303 / 2327737500) := by
  decide +kernel

theorem registered_width_separates_controls : 1 < reported.upper - reported.lower ∧
    reported.upper - reported.lower ≤ (6 : ℚ) / 5 := by
  decide +kernel

theorem tighter_band_inadequate_under_same_premises (candidate : Band)
    (fits : ∀ actual before after additional : ℝ,
      reference.Holds actual → observed.Holds before → intended.Holds after → MechanismSum mechanisms additional →
        candidate.Holds (after + (actual - before) + additional)) : 1 < candidate.upper - candidate.lower :=
  registered_width_separates_controls.1.trans_le (width_minimal reference observed intended mechanisms candidate fits)

#print axioms original_report_endpoints
#print axioms registered_width_separates_controls
#print axioms tighter_band_inadequate_under_same_premises

end StructuralStockTransportControls
