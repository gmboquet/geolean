import GeoLean.RiverFormation.R03.MigrationGate

open GeoLean.RiverFormation.R03.MigrationGate

private def gate : Gate := ⟨(0, 0), (10, 0)⟩
private def reverseGate : Gate := ⟨(10, 0), (-10, 0)⟩

theorem riverR03_migrationDirectedStations :
    gate.segmentParameter (7, -1) (7, 1) = 1/2 ∧
      gate.segmentStation (7, -1) (7, 1) = 7/10 ∧
      reverseGate.segmentStation (7, -1) (7, 1) = 3/10 := by
  decide +kernel

private def obliqueGate : Gate := ⟨(0, 0), (1, 1)⟩
private def obliqueLength : Band := ⟨1414213/1000000, 1414214/1000000⟩

theorem riverR03_migrationOutwardObliqueLength {length : ℝ} (nonnegative : 0 ≤ length)
    (squared : length ^ 2 = (obliqueGate.squaredLength : ℝ)) : obliqueLength.Contains length := by
  exact length_contains nonnegative (by decide +kernel) squared (by decide +kernel) (by decide +kernel)

private def exactLength : Band := ⟨10, 10⟩
private def baseline : Band := station exactLength (2/10) (1/4)
private def forecast : Band := station exactLength (6/10) (1/4)
private def followup : Band := station exactLength (7/10) (1/4)

theorem riverR03_migrationMatchesStagedComparison :
    followup.sub baseline = ⟨9/2, 11/2⟩ ∧
      absoluteError forecast followup = ⟨1/2, 3/2⟩ ∧
      (absoluteError forecast followup).normalized 20 = ⟨1/40, 3/40⟩ ∧
      relativeGain (absoluteError forecast followup) (absoluteError baseline followup) = ⟨2/3, 10/11⟩ ∧
      compare baseline forecast followup 20 (1/10) (1/20) = .within := by
  decide +kernel

theorem riverR03_migrationKeepsAdverseAndOpenDistinct :
    compare baseline (station exactLength (3/10) (1/4)) followup 20 (1/10) (1/20) = .adverse ∧
      compare baseline (station exactLength (5/10) (1/4)) followup 20 (1/10) (1/20) = .openEvidence ∧
      compare baseline baseline baseline 20 (1/10) (1/20) = .openEvidence := by
  decide +kernel

#print axioms Gate.on_line
#print axioms Gate.transverse_station
#print axioms length_contains
#print axioms station_contains
#print axioms comparison_displacement
#print axioms relativeGain_contains
#print axioms compare_within_sound
#print axioms compare_adverse_sound
#print axioms riverR03_migrationDirectedStations
#print axioms riverR03_migrationOutwardObliqueLength
#print axioms riverR03_migrationMatchesStagedComparison
#print axioms riverR03_migrationKeepsAdverseAndOpenDistinct
