import GeoLean.RiverFormation.R04.ReliefOriginals

open GeoLean.RiverFormation.R04.ReliefOriginals

/-! Controlled original JSON fixtures. These do not represent a field run. -/

private def original (pin text : String) : Original := ⟨pin, text.toUTF8.data.toList⟩
private def selected : Documents where
  request := original "sha256:2d86e5f4ce7adf4281ebf195439d31fe3fd1158db8a391f3eb325c464235d1f4"
    (include_str "../../fixtures/river_formation_r04_relief/request.json")
  clock := original "sha256:73a19ef1bde7ceca9fd4d358c8851c0317ce411245df909b5c6b04839bcd24c5"
    (include_str "../../fixtures/river_formation_r04_relief/clock.json")
  history := original "sha256:11070fa3eacb491a987993cb999f55c2a547d07e0d6d64f5ecee63f052983691"
    (include_str "../../fixtures/river_formation_r04_relief/history.json")
  candidate := original "sha256:0e6fcc9cfbb38ad1f1e5830434f60194dbe0a136d3ad349593102451a3b17c53"
    (include_str "../../fixtures/river_formation_r04_relief/candidate.json")
  report := original "sha256:c62f5b6448ce2de0a10ddfcee78da5ff106b556ecddbb7b8a80b997c5f550e26"
    (include_str "../../fixtures/river_formation_r04_relief/report.json")

private def changedClock : Documents := { selected with
  candidate := original "sha256:345848db9c03179e291d086e7eddb691e6ee0cfc1b2dd4f68a7fd61cdad88e87"
    (include_str "../../fixtures/river_formation_r04_relief/wrong-morphology-candidate.json")
  request := original "sha256:df59451aff76c6ebd635f411a78517a7853e15060e799000e5c6b2c5e5791359"
    (include_str "../../fixtures/river_formation_r04_relief/wrong-morphology-request.json") }

private def changedRadius : Documents := { selected with
  report := original "sha256:b8b3de7cc4ed7e55b690ef73ec40faa4008304e5438eabe379fa19aff49d9a58"
    (include_str "../../fixtures/river_formation_r04_relief/invented-radius.json") }

private def promoted : Documents := { selected with
  report := original "sha256:cd760c64992ae995eb834f720191d5346c388f4cd1814891057b9882b98ff111"
    (include_str "../../fixtures/river_formation_r04_relief/promoted-report.json") }

private inductive Observation (α : Type) where
  | observed (result : α)
  | rejected (failure : Failure)
  deriving DecidableEq

private def observe (pins : List String) (documents : Documents) (project : Report → α) : Observation α :=
  match check pins documents {} with
  | .ok checked => .observed (project checked.report)
  | .error failure => .rejected failure

private def terminalProjection (documents : Documents) : Observation (ℚ × Accuracy) :=
  observe documents.pins documents fun result => (result.radius, result.accuracy)

private def actionProjection (documents : Documents) : Observation (Option String × ℚ × ℚ) :=
  observe documents.pins documents fun result =>
    let row := result.rows.head?
    (row.bind (·.event), (row.map (·.preAction.lower)).getD 0, (row.map (·.closing.upper)).getD 0)

theorem riverR04_matches_original_radius_and_adverse_decision :
    terminalProjection selected = .observed (103 / 40, .openBound) := by
  decide +kernel

theorem riverR04_matches_original_dated_action :
    actionProjection selected = .observed (some "downstream-grade-action", -13 / 40, 63 / 40) := by
  decide +kernel

theorem riverR04_refuses_reselected_morphology_and_claims :
    terminalProjection changedClock = .rejected .inputsRejected ∧
    terminalProjection changedRadius = .rejected .calculationMismatch ∧
    terminalProjection promoted = .rejected .reportRejected ∧
    observe selected.pins changedRadius Report.radius = .rejected .originalMismatch := by
  decide +kernel

#print axioms Checked.inputByteMeaning
#print axioms Checked.reportByteMeaning
#print axioms Checked.encloses
#print axioms riverR04_matches_original_radius_and_adverse_decision
#print axioms riverR04_matches_original_dated_action
#print axioms riverR04_refuses_reselected_morphology_and_claims
