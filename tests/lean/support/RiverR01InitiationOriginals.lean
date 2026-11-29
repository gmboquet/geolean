import GeoLean.RiverFormation.R01.InitiationHorizon

open GeoLean.RiverFormation.R01.InitiationOriginals

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def original (digest text : String) : Original := ⟨digest, text.toUTF8.data.toList⟩

private def selection : Documents := {
  request := original "sha256:91d327f39152473392db128731f06e1fd857c8b499217ae451807f321f1f0dd5"
    (include_str "../../fixtures/river_formation_r01_initiation/request.json")
  chart := original "sha256:3a7fbf42d47429abecbda4d859d7a8f393289d469ee1f4ae3a07474965128d61"
    (include_str "../../fixtures/river_formation_r01_initiation/chart.json")
  model := original "sha256:ff34babcbc84121df4898bcb7b09163272928f8f73cc9c88eee73213f4f77c71"
    (include_str "../../fixtures/river_formation_r01_initiation/model.json")
  forcing := original "sha256:3c3fb7bceafa4ca8d19c0c0eabc18d245b1719f3b40a077aeedb8fc962e50e15"
    (include_str "../../fixtures/river_formation_r01_initiation/forcing.json")
  report := original "sha256:f1c15e9456889e6944ccc8b3385e470f214dfc5cfed68bb1232b520d0592a852"
    (include_str "../../fixtures/river_formation_r01_initiation/report.json")
}

private def expected : Report := {
  scope := ⟨"three-cell-catchment", "registered-grid", "survey-datum", "registered-event"⟩
  window := ⟨0, 3⟩
  exportVolume := ⟨12, 16⟩
  targets := [("head", ⟨⟨6, 9⟩, some (4 / 5), some 2, .initiation, .initiation, .within⟩),
    ("quiet", ⟨⟨0, 0⟩, none, none, .noInitiation, .noInitiation, .within⟩)]
  decision := .within
}

private inductive Observation where
  | ok (report : Report)
  | error (failure : Failure)
  deriving DecidableEq

private def observe (pins : List String) (documents : Documents) : Observation :=
  match check pins documents {} with
  | .ok checked => .ok checked.report
  | .error reason => .error reason

private def optimistic : Documents := { selection with
  report := original "sha256:fde01f59960336650688a92ba69d8e4ef91671d39e269ac96bb57aebd6ed21de"
    (include_str "../../fixtures/river_formation_r01_initiation/optimistic-report.json") }

private def promoted : Documents := { selection with
  report := original "sha256:4abde59c819009ae19b94137f4decce800abf2fecba0e801009247b947a3a942"
    (include_str "../../fixtures/river_formation_r01_initiation/promoted-report.json") }

private def late : Documents := { selection with
  request := original "sha256:b711dba765ec04eac6a5a4c5953146a759c8894de030a1f573148699b408792a"
    (include_str "../../fixtures/river_formation_r01_initiation/late-request.json")
  chart := original "sha256:73f0bdae2689c3da32c244d34ca8b7283aa6e27b3af65bf00a04e969e43e2c80"
    (include_str "../../fixtures/river_formation_r01_initiation/late-chart.json") }

theorem riverR01_exactReport : observe selection.pins selection = .ok expected := by
  decide +kernel

private def firstWindowHead : Option (Band × Band) := do
  let checked ← (check selection.pins selection {}).toOption
  let prepared ← prepare checked.inputs
  if supported : 0 < checked.inputs.segments.length ∧ 1 < checked.inputs.chart.cells.length then
    let window := prepared.windows.get ⟨0, supported.1⟩
    some (window.discharge ⟨1, supported.2⟩, window.exported)
  else none

theorem riverR01_exactFirstWindow : firstWindowHead = some (⟨3, 6⟩, ⟨4, 8⟩) := by
  decide +kernel

private def higherThresholdHead : Option TargetReport := do
  let checked ← (check selection.pins selection {}).toOption
  let prepared ← prepare checked.inputs
  let head ← checked.inputs.targets.find? (fun target => target.cell.name == "head")
  let alternative : Target := { head with threshold := 8, thresholdPositive := by decide }
  return (← prepared.targetRow alternative).2

theorem riverR01_preservesUnresolvedContact : higherThresholdHead =
    some ⟨⟨6, 9⟩, some (5 / 2), none, .unresolved, .initiation, .unresolved⟩ := by
  decide +kernel

theorem riverR01_rejectsForeignReport : observe selection.pins optimistic = .error .originalMismatch := by
  decide +kernel

theorem riverR01_rejectsWrongTimeBound : observe optimistic.pins optimistic = .error .calculationMismatch := by
  decide +kernel

theorem riverR01_rejectsPhysicalPromotion : observe promoted.pins promoted = .error .reportRejected := by
  decide +kernel

theorem riverR01_rejectsPostIssueTerrain : observe late.pins late = .error .inputsRejected := by
  decide +kernel

#print axioms Checked.inputByteMeaning
#print axioms Checked.reportByteMeaning
#print axioms Checked.recomputedOriginal
#print axioms Checked.preparedReplay
#print axioms CheckedSegment.dischargeEnclosed
#print axioms CheckedSegment.exportEnclosed
#print axioms CheckedSegment.rateEnclosed
#print axioms CheckedSegment.workEnclosed
#print axioms Clock.firstInWindow
#print axioms Prepared.targetSound
#print axioms Checked.reportedTargetSound
#print axioms riverR01_exactReport
#print axioms riverR01_exactFirstWindow
#print axioms riverR01_preservesUnresolvedContact
#print axioms riverR01_rejectsForeignReport
#print axioms riverR01_rejectsWrongTimeBound
#print axioms riverR01_rejectsPhysicalPromotion
#print axioms riverR01_rejectsPostIssueTerrain
