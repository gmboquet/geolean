import GeoLean.RiverFormation.R04.ReliefStages

/-! Carry each discrepancy and each dated jump through the same physical history. -/
namespace GeoLean.RiverFormation.R04.ReliefHistory

open ReliefStages

def Channels.zero : Channels := ⟨0, 0, 0, 0, 0, 0⟩

def Channels.add (old new : Channels) : Channels :=
  ⟨old.solver + new.solver, old.timeStep + new.timeStep, old.acceleration + new.acceleration,
    old.uplift + new.uplift, old.baseLevel + new.baseLevel, old.climate + new.climate⟩

structure Ledger where
  opening : ℚ
  stages : Channels
  engineering : ℚ
  deriving DecidableEq, Repr

def Ledger.initial (opening : Band) : Ledger := ⟨opening.radius, Channels.zero, 0⟩

def Ledger.radius (ledger : Ledger) : ℚ := ledger.opening + ledger.stages.total + ledger.engineering

def Ledger.beforeAction (ledger : Ledger) (stage : Stage) : Ledger :=
  { ledger with stages := Channels.add ledger.stages stage.increments }

def Ledger.afterAction (ledger : Ledger) (stage : Stage) : Ledger :=
  { ledger.beforeAction stage with engineering := ledger.engineering + stage.jumpRadius }

theorem Ledger.radius_initial (opening : Band) : (Ledger.initial opening).radius = opening.radius := by
  simp [Ledger.radius, Ledger.initial, Channels.zero, Channels.total]

theorem Ledger.radius_before (ledger : Ledger) (stage : Stage) :
    (ledger.beforeAction stage).radius = ledger.radius + stage.increments.total := by
  simp only [Ledger.beforeAction, Ledger.radius, Channels.add, Channels.total]
  ring

theorem Ledger.radius_after (ledger : Ledger) (stage : Stage) :
    (ledger.afterAction stage).radius = (ledger.beforeAction stage).radius + stage.jumpRadius := by
  simp [Ledger.afterAction, Ledger.beforeAction, Ledger.radius, add_assoc]

structure Enclosure where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def enclosure (center radius : ℚ) : Enclosure := ⟨center - radius, center + radius⟩

def Enclosure.Contains (range : Enclosure) (value : ℝ) : Prop := (range.lower : ℝ) ≤ value ∧ value ≤ (range.upper : ℝ)

theorem enclosure_sound {center radius : ℚ} {value : ℝ} (bounded : |value - (center : ℝ)| ≤ (radius : ℝ)) :
    (enclosure center radius).Contains value := by
  obtain ⟨lower, upper⟩ := abs_le.mp bounded
  simp only [Enclosure.Contains, enclosure, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith, by linarith⟩

structure StageRow where
  left : ℚ
  right : ℚ
  morphologyDuration : ℚ
  event : Option String
  preAction : Enclosure
  closing : Enclosure
  added : Channels
  engineering : ℚ
  deriving DecidableEq, Repr

def StageRow.make (stage : Stage) (ledger : Ledger) : StageRow :=
  ⟨stage.left, stage.right, stage.morphologyDuration, stage.action.map (·.id),
    enclosure stage.preAction (ledger.beforeAction stage).radius,
    enclosure stage.closing (ledger.afterAction stage).radius, stage.increments, stage.jumpRadius⟩

/-- The exact next candidate state and physical start are determined by the preceding stage. -/
inductive History : ℚ → ℚ → ℚ → ℚ → List Stage → Type
  | finish (atTime nominal : ℚ) : History atTime atTime nominal nominal []
  | step (stage : Stage) (solver : |stage.preAction - stage.predicted| ≤ stage.solverTolerance)
      {finish terminal : ℚ} {stages : List Stage}
      (rest : History stage.right finish stage.closing terminal stages) :
      History stage.left finish stage.opening terminal (stage :: stages)

def History.check : (left endTime opening : ℚ) → (stages : List Stage) →
    Option ((terminal : ℚ) × History left endTime opening terminal stages)
  | left, endTime, opening, [] =>
    if boundary : left = endTime then some ⟨opening, boundary ▸ .finish left opening⟩ else none
  | left, endTime, opening, stage :: stages =>
    if admitted : stage.left = left ∧ stage.opening = opening ∧ |stage.preAction - stage.predicted| ≤ stage.solverTolerance then do
      let ⟨terminal, rest⟩ ← check stage.right endTime stage.closing stages
      return ⟨terminal, by
        rw [← admitted.1, ← admitted.2.1]
        exact .step stage admitted.2.2 rest⟩
    else none

def History.run : {left right opening terminal : ℚ} → {stages : List Stage} →
    History left right opening terminal stages → Ledger → List StageRow × Ledger
  | _, _, _, _, _, .finish _ _, ledger => ([], ledger)
  | _, _, _, _, _, .step stage _ rest, ledger =>
    let (rows, final) := rest.run (ledger.afterAction stage)
    (StageRow.make stage ledger :: rows, final)

/-- Adjacent physical pieces share the realized post-action value. -/
inductive History.Realizes : {left right opening terminal : ℚ} → {stages : List Stage} →
    History left right opening terminal stages → ℝ → ℝ → List (ℝ × ℝ) → Prop
  | finish (atTime nominal : ℚ) (value : ℝ) : Realizes (.finish atTime nominal) value value []
  | step {stage : Stage} {solver : |stage.preAction - stage.predicted| ≤ stage.solverTolerance}
      {finish terminal : ℚ} {stages : List Stage} {rest : History stage.right finish stage.closing terminal stages}
      {physical uplift baseLevel incision : ℝ → ℝ} {jump final : ℝ} {observations : List (ℝ × ℝ)}
      (realized : Realization stage physical uplift baseLevel incision) (action : stage.JumpRealization jump)
      (tail : Realizes rest (physical stage.right + jump) final observations) :
      Realizes (.step stage solver rest) (physical stage.left) final
        ((physical stage.right, physical stage.right + jump) :: observations)

theorem History.run_sound {left right opening terminal : ℚ} {stages : List Stage}
    {history : History left right opening terminal stages} {physicalOpening physicalClosing : ℝ}
    {observations : List (ℝ × ℝ)} (realized : history.Realizes physicalOpening physicalClosing observations)
    (ledger : Ledger) (initial : |physicalOpening - (opening : ℝ)| ≤ (ledger.radius : ℝ)) :
    List.Forall₂ (fun row observed => row.preAction.Contains observed.1 ∧ row.closing.Contains observed.2)
        (history.run ledger).1 observations ∧
      |physicalClosing - (terminal : ℝ)| ≤ ((history.run ledger).2.radius : ℝ) := by
  induction realized generalizing ledger with
  | finish => exact ⟨.nil, initial⟩
  | @step stage solver finish terminal stages rest physical uplift baseLevel incision jump final observations
      realized action tail ih =>
    have within := stage.pre_action_bound realized
    have pre : |physical stage.right - (stage.preAction : ℝ)| ≤ ((ledger.beforeAction stage).radius : ℝ) := by
      rw [ledger.radius_before, Rat.cast_add]
      exact within.trans (add_le_add_right initial _)
    have closed : |physical stage.right + jump - (stage.closing : ℝ)| ≤ ((ledger.afterAction stage).radius : ℝ) := by
      rw [ledger.radius_after, Rat.cast_add]
      exact stage.closing_bound pre action
    obtain ⟨rows, terminalBound⟩ := ih _ closed
    exact ⟨.cons ⟨enclosure_sound pre, enclosure_sound closed⟩ rows, terminalBound⟩

structure Schedule where
  start : ℚ
  finish : ℚ
  ordered : start < finish
  initial : Band
  terminal : ℚ
  stages : List Stage
  exactHistory : History start finish initial.nominal terminal stages
  distinctActions : (stages.filterMap (fun stage => stage.action.map (·.id))).Nodup

def Schedule.check (start finish : ℚ) (initial : Band) (stages : List Stage) : Option Schedule :=
  if admitted : start < finish ∧ (stages.filterMap (fun stage => stage.action.map (·.id))).Nodup then do
    let ⟨terminal, history⟩ ← History.check start finish initial.nominal stages
    return ⟨start, finish, admitted.1, initial, terminal, stages, history, admitted.2⟩
  else none

def Schedule.rows (schedule : Schedule) : List StageRow := (schedule.exactHistory.run (.initial schedule.initial)).1

def Schedule.accumulated (schedule : Schedule) : Ledger := (schedule.exactHistory.run (.initial schedule.initial)).2

/-- Every pre-action, post-action and terminal enclosure follows from the original opening band. -/
theorem Schedule.encloses (schedule : Schedule) {physicalOpening physicalClosing : ℝ} {observations : List (ℝ × ℝ)}
    (admitted : schedule.initial.Contains physicalOpening)
    (realized : schedule.exactHistory.Realizes physicalOpening physicalClosing observations) :
    List.Forall₂ (fun row observed => row.preAction.Contains observed.1 ∧ row.closing.Contains observed.2)
      schedule.rows observations ∧ (enclosure schedule.terminal schedule.accumulated.radius).Contains physicalClosing := by
  have opening := schedule.initial.radius_sound admitted
  have initial : |physicalOpening - (schedule.initial.nominal : ℝ)| ≤ ((Ledger.initial schedule.initial).radius : ℝ) := by
    simpa only [Ledger.radius_initial] using opening
  obtain ⟨rows, terminal⟩ := History.run_sound realized (.initial schedule.initial) initial
  exact ⟨rows, enclosure_sound terminal⟩

end GeoLean.RiverFormation.R04.ReliefHistory
