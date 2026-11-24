import GeoLean.HAB.R03.ControlCounts

namespace GeoLean.ControlCountsFixture

open GeoLean.HAB.R03.ControlCounts

-- Unitless synthetic paired projections and their original-role pins.
def original : Selection where
  origins := {
    protocol := ⟨"sha256:5407edb713b15f2cfd992b23bcf69becaa3c547aafa0f80e467e0b0b52aa466d", 125⟩
    roster := ⟨"sha256:ea50bdd05650075df93405561b6f1cd6c212c6f9265979ccc46347cca200a19e", 170⟩
    bloomReadings := ⟨"sha256:0c9b9eddd660c527031a352c14b5116de5fe2e2207b1d51179415caef45548d7", 404⟩
    markerReadings := ⟨"sha256:2000bb6f48821380112b17aaaac456bbbe0f57de1a5ef102b7c4033268373ce6", 380⟩
    report := ⟨"sha256:768e0d85882f75bbc3d3115c136fb8ff5180012c398bcb521cd15e071854d6fb", 593⟩
    support := "synthetic-paired-environmental-controls"
  }
  criterion := ⟨1, 1⟩
  rows := [
    ⟨"control-1", .bounded ⟨2, 3⟩, .bounded ⟨2, 3⟩⟩,
    ⟨"control-2", .bounded ⟨2, 3⟩, .belowDetection (1 / 2)⟩,
    ⟨"control-3", .belowDetection (1 / 2), .belowDetection (1 / 2)⟩,
    ⟨"control-4", .belowDetection (1 / 2), .belowDetection (2)⟩,
    ⟨"control-5", .belowDetection (1 / 2), .bounded ⟨2, 3⟩⟩,
    ⟨"control-6", .bounded ⟨2, 3⟩, .missing⟩
  ]
  report := {
    registeredSamples := 6
    cells := [
      (⟨false, false⟩, ⟨1, 2⟩),
      (⟨false, true⟩, ⟨1, 2⟩),
      (⟨true, false⟩, ⟨1, 2⟩),
      (⟨true, true⟩, ⟨1, 2⟩)
    ]
  }

def noBloomAboveMarker : Cell := ⟨false, true⟩

theorem exact_control_roster_admitted : (check original original).isSome = true := by
  decide +kernel

theorem synthetic_cell_bands :
    original.report.registeredSamples = 6 ∧
      original.report.cells =
        [(⟨false, false⟩, ⟨1, 2⟩), (noBloomAboveMarker, ⟨1, 2⟩),
          (⟨true, false⟩, ⟨1, 2⟩), (⟨true, true⟩, ⟨1, 2⟩)] := by
  decide +kernel

theorem censored_and_missing_choices_retained :
    (original.rows[3]?).map (fun row => row.possibleCells original.criterion) =
      some [⟨false, false⟩, noBloomAboveMarker] ∧
    (original.rows[5]?).map (fun row => row.possibleCells original.criterion) =
      some [⟨true, false⟩, ⟨true, true⟩] := by
  decide +kernel

theorem two_no_bloom_above_marker_samples_are_compatible :
    Completion original.criterion noBloomAboveMarker original.rows 2 := by
  exact Completion.cons (actual := ⟨true, true⟩) (by decide +kernel)
    (Completion.cons (actual := ⟨true, false⟩) (by decide +kernel)
    (Completion.cons (actual := ⟨false, false⟩) (by decide +kernel)
    (Completion.cons (actual := noBloomAboveMarker) (by decide +kernel)
    (Completion.cons (actual := noBloomAboveMarker) (by decide +kernel)
    (Completion.cons (actual := ⟨true, false⟩) (by decide +kernel) Completion.nil)))))

#print axioms exact_control_roster_admitted
#print axioms synthetic_cell_bands
#print axioms censored_and_missing_choices_retained
#print axioms two_no_bloom_above_marker_samples_are_compatible

end GeoLean.ControlCountsFixture
