import GeoLean.Statistics.E2EFossilCounts

namespace GeoLean.E2EFossilCountSourceFixture

open GeoLean.Statistics.E2EFossilCounts
open GeoLean.Statistics.PoissonCountBounds (Censoring)

private def originalText := include_str "../../fixtures/e2e_observations/fossil_counts.csv"
private def bytes (text : String) := text.toUTF8.data.toList
private def original := bytes originalText

theorem original_count_modes :
    (readOriginalRoster original).map (List.map fun row =>
      (row.observation.name, row.observation.count, row.observation.censor)) =
      some [("fit-fossil-a", 3, .uncensored), ("fit-fossil-b", 2, .right),
        ("calibration-fossil-a", 4, .uncensored), ("calibration-fossil-b", 1, .left),
        ("confirmation-fossil-a", 2, .uncensored), ("confirmation-fossil-b", 3, .right)] := by
  decide +kernel

theorem original_source_cells :
    ∃ cells rows, originalCountCells original = some cells ∧
      readOriginalRoster original = some rows ∧
      List.Forall₂ (fun input (row : OriginalCountRow) => row.SourceCells input) cells rows := by
  have accepted : (readOriginalRoster original).isSome = true := by decide +kernel
  let rows := (readOriginalRoster original).get accepted
  have decoded : readOriginalRoster original = some rows := Option.eq_some_of_isSome accepted
  obtain ⟨cells, read, linked⟩ := readOriginalRoster_sourceCells decoded
  exact ⟨cells, rows, read, decoded, linked⟩

private def control (fields : String) : List UInt8 :=
  bytes ("observation_id,partition,chronology_id,specimen_id,classified_taxon,observed_count,censoring,count_lower,count_upper,preservation_group,detection_group,classification_group,unit,origin\n" ++
    "sample,fit,fit-age,specimen,taxon_a," ++ fields ++
    ",preservation-fit,detection-fit,classification-fit,count,controlled\n")

theorem single_row_controls_accept_valid_modes :
    ["3,none,3,3", "1,left,0,1", "2,right,2,inf"].all (fun fields =>
      (readOriginalRoster (control fields)).isSome) = true := by
  decide +kernel

theorem count_cell_spelling_preserved :
    readOriginalRoster (control "003,none,03,003") = readOriginalRoster (control "3,none,3,3") ∧
      (originalCountCells (control "003,none,03,003")).map
        (fun rows => ((rows.headD []).drop 5).take 4) = some ["003", "none", "03", "003"] := by
  decide +kernel

theorem changed_uncensored_lower_refused :
    readOriginalRoster (control "3,none,2,3") = none := by
  decide +kernel

theorem changed_left_lower_refused :
    readOriginalRoster (control "1,left,1,1") = none := by
  decide +kernel

theorem finite_right_upper_refused :
    readOriginalRoster (control "2,right,2,2") = none := by
  decide +kernel

#print axioms original_count_modes
#print axioms original_source_cells
#print axioms single_row_controls_accept_valid_modes
#print axioms count_cell_spelling_preserved
#print axioms changed_uncensored_lower_refused
#print axioms changed_left_lower_refused
#print axioms finite_right_upper_refused

end GeoLean.E2EFossilCountSourceFixture
