import GeoLean.Oil.R03.ChangedWellControl

namespace GeoLean.ChangedWellControlFixture

open GeoLean.Oil.R03.ChangedWellControl

-- Version geolean-oil-r03-changed-control-fixture/1, projected from schedule-v1.json.
def original : Selection where
  support := {
    clock := ⟨"sha256:cf54fab8958751627a6d41a22f6e0809c4f912b0559674f3ac3fe7118ed87907", 75⟩
    chart := ⟨"sha256:ce90d54e0af3d80021cc315fe61d72365e4cc02e1932d8c8c5eb1e68ecbe6ca4", 75⟩
    phaseBasis := ⟨"sha256:04ca4d90ff768672614e073e9c386ba885b35e1b42b91dbef9f9d5cb3a35c336", 58⟩
    model := ⟨"sha256:8b5614dc2d04e2a611428cde0db4d3157aa9b48372cbdfe59105b7e375330c25", 207⟩
    baselineSchedule := ⟨"sha256:ff1874048d69869bade2dbb73b8dbde534375847fccaa2b9dd3ae37af5bd79f7", 476⟩
    changedSchedule := ⟨"sha256:a70b20e7fe53cf63d4896bad8ea3760532862792c6c69bfb440cee5388cceba1", 475⟩
    registration := ⟨"sha256:6458d83cff24d98b762251872ef405ab65b1463788432cdc892c7b67cb2ec147", 312⟩
    baselineOutput := ⟨"sha256:9097de51cd9537f74681e1c7f69820ed83f1537bbcb4429326f20a52c4af11c1", 268⟩
    changedOutput := ⟨"sha256:ff1047eab614a5a395f8ddbc7b6bae8a5cef75c4c7cc29d9e35f74f7291956ae", 263⟩
    well := "synthetic-well"
    start := 0
    finish := 6
  }
  baseline := [{ start := 0, finish := 2, reservoirPressure := 100, setpoint := 90, productivity := 2, rateCap := 25, liquidFraction := 1 / 4 },
    { start := 2, finish := 5, reservoirPressure := 100, setpoint := 95, productivity := 2, rateCap := 20, liquidFraction := 1 / 4 },
    { start := 5, finish := 6, reservoirPressure := 95, setpoint := 100, productivity := 2, rateCap := 20, liquidFraction := 1 / 2 }]
  changed := [{ start := 0, finish := 2, reservoirPressure := 100, setpoint := 90, productivity := 2, rateCap := 25, liquidFraction := 1 / 4 },
    { start := 2, finish := 5, reservoirPressure := 100, setpoint := 70, productivity := 2, rateCap := 20, liquidFraction := 1 / 4 },
    { start := 5, finish := 6, reservoirPressure := 95, setpoint := 100, productivity := 2, rateCap := 20, liquidFraction := 1 / 2 }]
  changedIndex := 1
  newSetpoint := 70
  baselineEndpoints := [{ pressure := 100, liquidRate := 5, gasRate := 15 },
    { pressure := 100, liquidRate := 5 / 2, gasRate := 15 / 2 },
    { pressure := 95, liquidRate := 0, gasRate := 0 }]
  changedEndpoints := [{ pressure := 100, liquidRate := 5, gasRate := 15 },
    { pressure := 100, liquidRate := 5, gasRate := 15 },
    { pressure := 95, liquidRate := 0, gasRate := 0 }]

theorem original_control_admits_both_independent_phase_rates :
    (check original original).isSome = true := by
  decide +kernel

theorem changed_slot_rate_cap_and_pressures :
    (original.changedEndpoints[1]?) = some ⟨100, 5, 15⟩ ∧
    (original.baselineEndpoints[1]?) = some ⟨100, 5 / 2, 15 / 2⟩ ∧
    (original.changedEndpoints[2]?) = some ⟨95, 0, 0⟩ ∧
    original.changedEndpoints.map Endpoints.pressure = original.baselineEndpoints.map Endpoints.pressure := by
  decide +kernel

theorem exact_integrated_phase_amounts :
    (original.baseline.map Row.liquidAmount).sum = 35 / 2 ∧
    (original.baseline.map Row.gasAmount).sum = 105 / 2 ∧
    (original.changed.map Row.liquidAmount).sum = 25 ∧
    (original.changed.map Row.gasAmount).sum = 75 := by
  decide +kernel

#print axioms original_control_admits_both_independent_phase_rates
#print axioms changed_slot_rate_cap_and_pressures
#print axioms exact_integrated_phase_amounts

end GeoLean.ChangedWellControlFixture
