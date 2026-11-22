import GeoLean.Statistics.E2EChronologyObservations

namespace GeoLean.SharedChronologyContextFixture
open GeoLean.Statistics.E2EChronologyObservations
open GeoLean.Statistics.E2EChronologyObservations.EpochFrame
open GeoLean.Wire MeasureTheory

private def bpPin := "sha256:55032b0cc6f533ede920ba2dda5ef7a93a68f170047f20f62c8b3c7cf08b445b"
private def cePin := "sha256:cc13c65df120c1e5e898f37952dd06f1837afd77ed1b55fe1fa43d2dd924794d"
private def targetPin := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

private def axisText (identifier unit direction epoch pin : String) : String :=
  r#"{"canonical_meaning":"years-CE/v1","convention_id":""# ++ identifier ++
    r#"","direction":""# ++ direction ++ r#"","epoch_offset":""# ++ epoch ++
    r#"","source_digest":""# ++ pin ++ r#"","unit":""# ++ unit ++ r#""}"#

private def targetText (name axis lower upper : String) : String :=
  r#"{"axis":"# ++ axis ++ r#","canonical_support":{"lower":"1850/1","upper":"1900/1"},"dimension":[0,0,1,0,0,0,0],"id":"target:chronology/"# ++
    name ++ r#"","identity":""# ++ targetPin ++
    r#"","kind":"nominal-age","operator":null,"scale":"1/1","support":{"lower":""# ++
    lower ++ r#"","upper":""# ++ upper ++ r#""}}"#

private def dateText (name : String) : String :=
  let bp := targetText name (axisText "BP1950-year/v1" "year" "reverse" "1950/1" bpPin) "50/1" "100/1"
  let ce := targetText name (axisText "calendar-CE-year/v1" "year" "forward" "0/1" cePin) "1850/1" "1900/1"
  let kyr := targetText name (axisText "BP1950-kyr/v1" "kiloyear" "reverse" "1950/1" bpPin) "1/20" "1/10"
  r#"{"bp_kiloyear":"# ++ kyr ++ r#","bp_year":"# ++ bp ++ r#","ce_year":"# ++ ce ++
    r#","chronology_id":""# ++ name ++
    r#"","observation_support_preserved":true,"partition":"fit","roundtrip_bp_year":"# ++ bp ++
    r#","shared_error_group":"group-a","target_identity":""# ++ targetPin ++ r#""}"#

private def epochText (epoch : String) : String :=
  r#"{"applies_to":"chronology nominal-age targets only","bp_meaning":"years before 1950 CE","canonical_meaning":"years-CE/v1","dimensionless_model_time_calibration_established":false,"empirical_calibration_established":false,"format":"scicert-e2e-bp1950-ce-epoch-map/0.1","id":"BP1950-CE/v1","identity":"sha256:ce2ff8747f997fdfe5e30d3799be28fdfc6eb6fbef857a18ef9b73194e1c3884","reference_epoch_ce":""# ++ epoch ++ r#""}"#

private def contextText (first second epoch : String) : String :=
  r#"{"case_id":"e2e-geoscience/v1","chronology":["# ++ dateText first ++ "," ++ dateText second ++
    r#"],"epoch_map":"# ++ epochText epoch ++ r#","format":"scicert-e2e-scientific-context/0.1"}"#

private def group : DateGroup := ⟨"group-a", "fit", 50, 100⟩
private def roster : Roster := ⟨[⟨"date-a", group⟩, ⟨"date-b", group⟩], [group]⟩
private def limits : Limits := {bytes := 8192, depth := 20, nodes := 512}
private def original := contextText "date-a" "date-b" "1950/1"

private def replayOriginal (source : String) : Option (List AcceptedDate) :=
  replayOriginalCoordinates roster source.toUTF8.data.toList limits

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exact_ordered_original_date_supports :
    ∃ retained, replayOriginal original = some retained ∧
      retained.map AcceptedDate.original = roster.rows ∧
      ∀ row ∈ retained, row.coordinates.ce.realSupport = row.coordinates.bp.realSupport ∧
        row.coordinates.kiloyear.realSupport = row.coordinates.bp.realSupport ∧
        row.coordinates.roundtrip.realSupport = row.coordinates.bp.realSupport := by
  have present : (replayOriginal original).isSome = true := by decide +kernel
  cases accepted : replayOriginal original with
  | none => simp [accepted] at present
  | some retained =>
    have verified := replayOriginalCoordinates_support (roster := roster)
      (bytes := original.toUTF8.data.toList) (limits := limits) accepted
    exact ⟨retained, rfl, verified.2.1, fun row member => (verified.2.2 row member).2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem swapped_original_rows_refused :
    (replayOriginal (contextText "date-b" "date-a" "1950/1")).isNone = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem foreign_original_epoch_refused :
    (replayOriginal (contextText "date-a" "date-b" "1951/1")).isNone = true := by
  decide +kernel

theorem actual_original_group_atom_mass :
    group.ageIndexPMF ⟨0, by decide +kernel⟩ = (51 : ENNReal)⁻¹ := by
  rw [group.ageIndexPMF_mass]
  rfl

theorem checked_context_retains_two_actual_canonical_laws :
    ∃ retained, replayOriginal original = some retained ∧
      ∀ row ∈ retained, ∃ bp ce kyr,
        let law : Measure ℝ := row.original.group.agePMF.toMeasure
        row.coordinates.bp.axis = some bp ∧ row.coordinates.ce.axis = some ce ∧
        row.coordinates.kiloyear.axis = some kyr ∧
        Measure.map ce.toCanonicalReal (Measure.map (bp.convertReal ce) law) =
          Measure.map bp.toCanonicalReal law ∧
        Measure.map kyr.toCanonicalReal (Measure.map (bp.convertReal kyr) law) =
          Measure.map bp.toCanonicalReal law := by
  obtain ⟨retained, accepted, _, _⟩ := exact_ordered_original_date_supports
  refine ⟨retained, accepted, ?_⟩
  intro row _
  exact ⟨_, _, _, row.coordinates.canonical_group_law⟩

#print axioms actual_original_group_atom_mass
#print axioms checked_context_retains_two_actual_canonical_laws
#print axioms exact_ordered_original_date_supports
#print axioms swapped_original_rows_refused
#print axioms foreign_original_epoch_refused

end GeoLean.SharedChronologyContextFixture
