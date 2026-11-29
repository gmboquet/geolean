import GeoLean.Oil.R01.OriginalThermalBalance

namespace GeoLean.Oil.R01.OriginalThermalBalance.Fixture

set_option maxRecDepth 65000
set_option maxHeartbeats 30000000

private def review (registration trace : String) (pins : Originals) : Option Report :=
  (replay registration.toUTF8.data.toList trace.toUTF8.data.toList
    ⟨4194304, 16, 140000, 8192⟩ pins).map (fun checked => checked.balance.report)

private def nominalPins : Originals :=
  ⟨"sha256:f089fbfc8cc61ea6814072142ee10848a4938008a61390d81d32c17dc38d760a", "sha256:84e6665b55e31a64868b80d8a255436c7ae9355b1ea806a1620d84c72921004e",
    "sha256:4eaff9da33523b68e2a2d7a332a70795a78d45b548ab3292ec4c599b6544fc7f", "sha256:b73da831c5038ddfcbb56937f3ff94b9fe51fbeade8067115d0cd2c1a4016b0e"⟩

private def nominal :=
  review (include_str "fixtures/oil-r01-thermal/nominal-registration.json")
    (include_str "fixtures/oil-r01-thermal/nominal-trace.json") nominalPins

private def adversePins : Originals :=
  ⟨"sha256:176b46c93b6216a44ceb206a83284005ffd560c4fbf04e093d0c54063d44b7ee", "sha256:84e6665b55e31a64868b80d8a255436c7ae9355b1ea806a1620d84c72921004e",
    "sha256:4eaff9da33523b68e2a2d7a332a70795a78d45b548ab3292ec4c599b6544fc7f", "sha256:c1e8610b554312049ca828ddf21680777f9ef775646a5f2b1aea344b350b3588"⟩

private def adverse :=
  review (include_str "fixtures/oil-r01-thermal/adverse-registration.json")
    (include_str "fixtures/oil-r01-thermal/adverse-trace.json") adversePins

private def foreignPins : Originals :=
  ⟨"sha256:722bb047e253100dc0673bd7682fc4ac0182ead43a5a2254f0d5a39cb4a13a55", "sha256:84e6665b55e31a64868b80d8a255436c7ae9355b1ea806a1620d84c72921004e",
    "sha256:4eaff9da33523b68e2a2d7a332a70795a78d45b548ab3292ec4c599b6544fc7f", "sha256:39c508f4d4c345987987fa8b1bdf2faf1f1c3fe431ca8dba5de3fcf2433fe5d3"⟩

private def foreign :=
  review (include_str "fixtures/oil-r01-thermal/foreign-registration.json")
    (include_str "fixtures/oil-r01-thermal/foreign-trace.json") foreignPins

private def heat_massPins : Originals :=
  ⟨"sha256:d7c35907a81ef0051cf315873bc5e9164f93721f86e384cf44555bf1b9d8c38d", "sha256:84e6665b55e31a64868b80d8a255436c7ae9355b1ea806a1620d84c72921004e",
    "sha256:4eaff9da33523b68e2a2d7a332a70795a78d45b548ab3292ec4c599b6544fc7f", "sha256:7905ae5edb6c8eac2568254ad82b04a1b1d866aedb30cb42258030bdfc2fe01c"⟩

private def heat_mass :=
  review (include_str "fixtures/oil-r01-thermal/heat-mass-registration.json")
    (include_str "fixtures/oil-r01-thermal/heat-mass-trace.json") heat_massPins

-- Oil: [7, 7] + [2, 2] − [9, 10] = [-1, 0].
-- Gas: [8, 8] + [-2, -2] − [6, 6] = [0, 0].
-- Energy: [151, 152] − 5 + 4 − [150, 151] = [-1, 1].
#guard nominal == some ⟨[("oil", ⟨⟨-1, 0⟩, 1, 1, .withinTolerance⟩),
                     ("gas", ⟨⟨0, 0⟩, 0, 0, .withinTolerance⟩)],
      ⟨⟨-1, 1⟩, 1, 1, .withinTolerance⟩, .withinTolerance⟩

-- A negative gas residual stays adverse even though energy overlaps its tolerance.
#guard adverse == some ⟨[("oil", ⟨⟨-1, 0⟩, 1, 1, .withinTolerance⟩),
                     ("gas", ⟨⟨-2, -2⟩, 0, 2, .outsideTolerance⟩)],
      ⟨⟨-1, 2⟩, 1, 2, .unresolved⟩, .outsideTolerance⟩

#guard foreign.isNone
#guard heat_mass.isNone

private def verifiesReport (text : String) : Bool :=
  matchesReport (include_str "fixtures/oil-r01-thermal/nominal-registration.json").toUTF8.data.toList
    (include_str "fixtures/oil-r01-thermal/nominal-trace.json").toUTF8.data.toList
    text.toUTF8.data.toList ⟨4194304, 16, 140000, 32768⟩ nominalPins

private def reported := include_str "fixtures/oil-r01-thermal/nominal-balance.json"
theorem exact_original_report : verifiesReport reported = true := by decide +kernel

#guard !verifiesReport (reported.replace "\"unit\":\"J\"" "\"unit\":\"kg\"")

#print axioms exact_original_report

end GeoLean.Oil.R01.OriginalThermalBalance.Fixture
