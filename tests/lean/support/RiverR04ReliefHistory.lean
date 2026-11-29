import GeoLean.RiverFormation.R04.ReliefHistory

open GeoLean.RiverFormation.R04.ReliefHistory
open GeoLean.RiverFormation.R04.ReliefStages
open GeoLean.RiverFormation.R04.IntegralContraction

/-! Controlled stages transcribed from the SciCert R04 physical-clock fixture. -/

private def exactBand (center : ℚ) : Band := ⟨center, center, center, le_rfl, le_rfl⟩

private def scheduledAction (uncertain : Bool) : Action :=
  ⟨"downstream-grade-action", 1,
    if uncertain then ⟨-3, -13 / 4, -11 / 4, by decide +kernel, by decide +kernel⟩ else exactBand (-3)⟩

private def first (uncertain : Bool) (pre : ℚ) : Stage where
  left := 0
  right := 1
  ordered := by decide +kernel
  factor := 2
  accelerated := by decide +kernel
  morphologyDuration := 2
  morphologyExact := by decide +kernel
  opening := 4
  preAction := pre
  closing := pre + (scheduledAction uncertain).jump.nominal
  uplift := if uncertain then ⟨0, -1 / 10, 1 / 5, by decide +kernel, by decide +kernel⟩ else exactBand 0
  baseLevel := if uncertain then ⟨0, -1 / 8, 0, by decide +kernel, le_rfl⟩ else exactBand 0
  incision := if uncertain then ⟨1 / 4, 1 / 8, 3 / 8, by decide +kernel, by decide +kernel⟩ else exactBand (1 / 4)
  physicalIncision := by cases uncertain <;> decide +kernel
  solverTolerance := 0
  action := some (scheduledAction uncertain)
  actionTime := by
    intro event member
    have same : scheduledAction uncertain = event := by simpa using member
    rw [← same]
    rfl
  actionExact := rfl

private def repeatedAction : Action := ⟨"downstream-grade-action", 3, exactBand 0⟩

private def second (left opening : ℚ) (ordered : left < 3) (repeatAction : Bool) : Stage where
  left := left
  right := 3
  ordered := ordered
  factor := 3
  accelerated := by decide +kernel
  morphologyDuration := 3 * (3 - left)
  morphologyExact := rfl
  opening := opening
  preAction := opening
  closing := opening + 0
  uplift := exactBand (1 / 2)
  baseLevel := exactBand (1 / 2)
  incision := exactBand (1 / 2)
  physicalIncision := by decide +kernel
  solverTolerance := 0
  action := if repeatAction then some repeatedAction else none
  actionTime := by
    intro event member
    cases repeatAction
    · simp at member
    · have same : repeatedAction = event := by simpa using member
      rw [← same]
      rfl
  actionExact := by cases repeatAction <;> rfl

private def prepare (uncertain : Bool) : Option Schedule :=
  Schedule.check 0 3 (exactBand 4) [first uncertain 2, second 1 (-1) (by decide +kernel) false]

private def firstRow (uncertain : Bool) : Option StageRow := do
  let selected ← prepare uncertain
  selected.rows.head?

theorem riverR04_keeps_selected_action_enclosures : firstRow false = some
    ⟨0, 1, 2, some "downstream-grade-action", ⟨1 / 2, 7 / 2⟩, ⟨-5 / 2, 1 / 2⟩,
      ⟨0, 1 / 2, 1, 0, 0, 0⟩, 0⟩ := by
  decide +kernel

private def terminal (uncertain : Bool) : Option (ℚ × Enclosure) := do
  let selected ← prepare uncertain
  let radius := selected.accumulated.radius
  return (radius, enclosure selected.terminal radius)

theorem riverR04_retains_terminal_physical_enclosure : terminal false = some (3 / 2, ⟨-5 / 2, 1 / 2⟩) := by
  decide +kernel

theorem riverR04_separates_signed_drivers_and_engineering :
    (prepare true).map Schedule.accumulated = some ⟨0, ⟨0, 1 / 2, 1, 1 / 5, 1 / 8, 1 / 2⟩, 1 / 4⟩ ∧
    terminal true = some (103 / 40, ⟨-143 / 40, 63 / 40⟩) := by
  decide +kernel

theorem riverR04_refuses_unexplained_solver_residual :
    (Schedule.check 0 3 (exactBand 4)
      [first false (5 / 2), second 1 (-1 / 2) (by decide +kernel) false]).isNone = true := by
  decide +kernel

theorem riverR04_refuses_duplicate_action_or_clock_gap :
    (Schedule.check 0 3 (exactBand 4) [first false 2, second 1 (-1) (by decide +kernel) true]).isNone = true ∧
    (Schedule.check 0 3 (exactBand 4) [first false 2, second (3 / 2) (-1) (by decide +kernel) false]).isNone = true := by
  decide +kernel

#print axioms Trace.abs_growth
#print axioms drift_antitone
#print axioms Stage.solver_error
#print axioms Stage.drift_defect
#print axioms Stage.pre_action_bound
#print axioms Stage.closing_bound
#print axioms History.run_sound
#print axioms Schedule.encloses
#print axioms riverR04_keeps_selected_action_enclosures
#print axioms riverR04_retains_terminal_physical_enclosure
#print axioms riverR04_separates_signed_drivers_and_engineering
#print axioms riverR04_refuses_unexplained_solver_residual
#print axioms riverR04_refuses_duplicate_action_or_clock_gap
