import GeoLean.Oil.R03.WellControlSource
import GeoLean.Language.V1.Parser

/-! A controlled changed producer keeps the baseline oil rate across two
registered setpoint changes. Horizon totals alone therefore agree. -/
namespace GeoLean.OilR03OriginalControls

open GeoLean.Oil.R03.WellControlVolumes GeoLean.Oil.R03.WellControlSource

set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

private def bytes := GeoLean.Language.V1.Parser.utf8Bytes
private def documents : Documents :=
  ⟨bytes (include_str "../../fixtures/oil_r03_well_controls/registration.json"),
   bytes (include_str "../../fixtures/oil_r03_well_controls/schedule.json"),
   bytes (include_str "../../fixtures/oil_r03_well_controls/baseline.json"),
   bytes (include_str "../../fixtures/oil_r03_well_controls/changed.json"),
   bytes (include_str "../../fixtures/oil_r03_well_controls/result.json")⟩

private def selected : Selection :=
  ⟨"sha256:4b4188c100dcf589c7b8585ce7a9bd58de190a76d9674411d8e5f4aee56639a4",
   ⟨⟨"sha256:efc18dea165ea565f157e6d82b7a91e2476728c9182e725d03cba464c288f0a9",
     "sha256:04fa39c44de32cd7eeb4b60dcc189980cf6270a4b15eda2eb4b526b56a72ca02",
     "sha256:1a2758a527dba17ec76e94113f09f9aa5b8a1fd697cce839d2b2b3001fc54bdb"⟩,
     "sha256:e0583527750ad935f094645a58427f35cc2c6c38568bf7697bafd0d4057bada5",
     "sha256:eabb3d6a9d2f56d68c7482853678cf3e12e7faa3b60bb2e3827ac699e694dbae"⟩⟩

private def scope : Scope := ⟨"controlled-well", "completion-1", "meter-1", "local", "test-start", "ground-meter"⟩

private def horizon : Window := ⟨0, 120, by decide⟩
private def firstWindow : Window := ⟨0, 60, by decide⟩
private def secondWindow : Window := ⟨60, 120, by decide⟩
private def oilAndWater (oil water : Band) : PhaseBands := [("oil", oil), ("water", water)]

private def registered : Registration := ⟨scope, -1, horizon, ["oil", "water"], "oil", 0, selected.originals⟩
private def plan : Schedule := ⟨scope, -1,
  [⟨"first", firstWindow, ⟨1, 3 / 2⟩⟩, ⟨"second", secondWindow, ⟨1, 1 / 2⟩⟩]⟩

private def means (window : Window) (water : ℚ) : Bin :=
  ⟨window, oilAndWater (Band.point 1) (Band.point water)⟩

private def baseline : Trace :=
  ⟨scope, .baseline, selected.originals.sources, [[means firstWindow 0], [means secondWindow 0]]⟩

private def changed : Trace :=
  ⟨scope, .changed, selected.originals.sources,
    [[means ⟨0, 20, by decide⟩ (1 / 2), means ⟨20, 60, by decide⟩ (1 / 2)], [means secondWindow 0]]⟩

private def result := project selected registered plan baseline changed

private theorem originalRegistration :
    Wire.Fields.decodeBytes decodeRegistration documents.registration wireLimits = some registered := by
  decide +kernel

private theorem originalSchedule :
    Wire.Fields.decodeBytes decodeSchedule documents.schedule wireLimits = some plan := by
  decide +kernel

private def readTrace := decodeTrace registered.phases (plan.stages.map ScheduledStage.name)

private theorem originalBaseline :
    Wire.Fields.decodeBytes readTrace documents.baseline wireLimits = some baseline := by
  decide +kernel

private theorem originalChanged :
    Wire.Fields.decodeBytes readTrace documents.changed wireLimits = some changed := by
  decide +kernel

private theorem originalResult :
    Wire.Fields.decodeBytes (decodeResult registered.phases) documents.result wireLimits = some result := by
  decide +kernel

private def checked : Checked selected documents :=
  ⟨registered, plan, baseline, changed, result, originalRegistration, originalSchedule,
    originalBaseline, originalChanged, originalResult, by decide +kernel, rfl⟩

theorem original_equal_oil_total_preserves_adverse_stages :
    (replay selected documents).map (fun admitted => (
        phaseBand admitted.result.effect "oil", phaseBand admitted.result.effect "water",
        admitted.result.stages.map (fun row => row.branches.changed.residual),
        admitted.result.decision)) =
      some (Band.point 0, Band.point 30, [Band.point (-1 / 2), Band.point (1 / 2)], .outside) := by
  rw [replay_eq_some checked]
  decide +kernel

private def overridden : Documents := {documents with
  changed := bytes (include_str "../../fixtures/oil_r03_well_controls/pressure-override.json")}

private theorem overrideDoesNotDecode :
    Wire.Fields.decodeBytes readTrace overridden.changed wireLimits = none := by
  decide +kernel

theorem original_pressure_override_is_refused : replay selected overridden = none :=
  replay_refuses_changed_trace originalRegistration originalSchedule originalBaseline overrideDoesNotDecode

theorem uncertain_bin_is_weighted_by_exact_duration :
    let uncertain : Bin := ⟨⟨0, 15, by decide⟩, oilAndWater ⟨9 / 10, 11 / 10⟩ (Band.point 0)⟩
    let stable := means ⟨15, 60, by decide⟩ 0
    let row := projectBranch ["oil", "water"] "oil" firstWindow [uncertain, stable] 1 0
    phaseBand row.production "oil" = ⟨117 / 2, 123 / 2⟩ ∧ row.meanOilRate = ⟨39 / 40, 41 / 40⟩ ∧
      row.decision = .unresolved := by
  decide +kernel

#print axioms original_equal_oil_total_preserves_adverse_stages
#print axioms original_pressure_override_is_refused
#print axioms uncertain_bin_is_weighted_by_exact_duration

end GeoLean.OilR03OriginalControls
