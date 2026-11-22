import GeoLean.General.ScientificTypes
import Mathlib.Data.List.Scan

/-! Exact finite coupled affine updates with independently recorded interface inputs. -/
namespace GeoLean.Dynamics.CoupledExchangeHistory

abbrev State := Fin 2 → ℚ

def peer (direction : Fin 2) : Fin 2 := direction + 1

structure Model where
  persistence : State
  coupling : State
  forcing : State
  deriving DecidableEq

/-- Each row consumes the value actually delivered by the opposite component. -/
def Model.update (model : Model) (before received : State) : State :=
  fun i => model.persistence i * before i + model.coupling i * received i + model.forcing i

/-- The reference update uses the exact previous state across both interfaces. -/
def Model.exact (model : Model) (before : State) : State :=
  model.update before (fun i => before (peer i))

theorem Model.exact_iff (model : Model) (before after : State) :
    (∀ i, after i = model.persistence i * before i + model.coupling i * before (peer i) +
      model.forcing i) ↔ after = model.exact before :=
  ⟨fun equations => funext equations, fun equal i => congrFun equal i⟩

def Model.amplify (model : Model) (radius : State) : State :=
  fun i => |model.persistence i| * radius i + |model.coupling i| * radius (peer i)

def Model.residual (model : Model) (before received after : State) : State :=
  fun i => |after i - model.update before received i|

def Model.mismatch (model : Model) (before received : State) : State :=
  fun i => |model.coupling i| * |received i - before (peer i)|

theorem Model.amplify_mono (model : Model) {first second : State}
    (ordered : ∀ i, first i ≤ second i) (i : Fin 2) :
    model.amplify first i ≤ model.amplify second i :=
  add_le_add (mul_le_mul_of_nonneg_left (ordered i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (ordered (peer i)) (abs_nonneg _))

/-- The residual is measured against the actual possibly stale input. The
interface discrepancy is evaluated separately before amplification. -/
theorem Model.step_bound (model : Model) (reference before received after : State)
    {radius : State} (initial : ∀ i, |before i - reference i| ≤ radius i) (i : Fin 2) :
    |after i - model.exact reference i| ≤
      model.amplify radius i + model.residual before received after i + model.mismatch before received i := by
  have decompose : after i - model.exact reference i =
      (model.persistence i * (before i - reference i) +
        model.coupling i * (before (peer i) - reference (peer i))) +
      (after i - model.update before received i) +
      model.coupling i * (received i - before (peer i)) := by
    unfold Model.exact Model.update
    ring
  have propagated : |model.persistence i * (before i - reference i) +
      model.coupling i * (before (peer i) - reference (peer i))| ≤ model.amplify radius i := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    exact model.amplify_mono initial i
  rw [decompose]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add_right propagated _)) (by rw [abs_mul]; rfl))

structure Observation where
  received : State
  after : State
  deriving DecidableEq

structure Channels where
  initial : State
  solver : State
  interface : State
  deriving DecidableEq

def Channels.total (channels : Channels) : State :=
  fun i => channels.initial i + channels.solver i + channels.interface i

def Channels.Nonnegative (channels : Channels) : Prop :=
  (∀ i, 0 ≤ channels.initial i) ∧ (∀ i, 0 ≤ channels.solver i) ∧ (∀ i, 0 ≤ channels.interface i)

/-- Measure the initial discrepancy from the two selected initial states. -/
def Channels.start (reference candidate : State) : Channels :=
  ⟨fun i => |candidate i - reference i|, fun _ => 0, fun _ => 0⟩

def Channels.advance (channels : Channels) (model : Model) (before : State)
    (observed : Observation) : Channels :=
  ⟨model.amplify channels.initial,
    fun i => model.amplify channels.solver i + model.residual before observed.received observed.after i,
    fun i => model.amplify channels.interface i + model.mismatch before observed.received i⟩

theorem Channels.start_nonnegative (reference candidate : State) :
    (Channels.start reference candidate).Nonnegative :=
  ⟨fun _ => abs_nonneg _, fun _ => le_rfl, fun _ => le_rfl⟩

theorem Channels.advance_nonnegative {channels : Channels} (nonnegative : channels.Nonnegative)
    (model : Model) (before : State) (observed : Observation) :
    (channels.advance model before observed).Nonnegative := by
  have propagated {radius : State} (valid : ∀ i, 0 ≤ radius i) (i : Fin 2) :
      0 ≤ model.amplify radius i :=
    add_nonneg (mul_nonneg (abs_nonneg _) (valid i)) (mul_nonneg (abs_nonneg _) (valid (peer i)))
  exact ⟨propagated nonnegative.1,
    fun i => add_nonneg (propagated nonnegative.2.1 i) (abs_nonneg _),
    fun i => add_nonneg (propagated nonnegative.2.2 i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))⟩

theorem Channels.advance_sound (channels : Channels) (model : Model) (reference before : State)
    (observed : Observation) (incoming : ∀ i, |before i - reference i| ≤ channels.total i)
    (i : Fin 2) :
    |observed.after i - model.exact reference i| ≤ (channels.advance model before observed).total i := by
  apply (model.step_bound reference before observed.received observed.after incoming i).trans
  apply le_of_eq
  simp only [Channels.total, Channels.advance, Model.amplify]
  ring

structure Stage where
  model : Model
  observed : Observation

structure Checkpoint where
  reference : State
  candidate : State
  channels : Channels
  deriving DecidableEq

def Checkpoint.Sound (point : Checkpoint) : Prop :=
  point.channels.Nonnegative ∧ ∀ i, |point.candidate i - point.reference i| ≤ point.channels.total i

def Checkpoint.start (reference candidate : State) : Checkpoint :=
  ⟨reference, candidate, Channels.start reference candidate⟩

def Checkpoint.advance (point : Checkpoint) (stage : Stage) : Checkpoint :=
  ⟨stage.model.exact point.reference, stage.observed.after,
    point.channels.advance stage.model point.candidate stage.observed⟩

theorem Checkpoint.start_sound (reference candidate : State) :
    (Checkpoint.start reference candidate).Sound := by
  refine ⟨Channels.start_nonnegative _ _, fun i => ?_⟩
  exact le_of_eq (by simp [Checkpoint.start, Channels.start, Channels.total])

theorem Checkpoint.advance_sound {point : Checkpoint} (sound : point.Sound) (stage : Stage) :
    (point.advance stage).Sound :=
  ⟨Channels.advance_nonnegative sound.1 _ _ _, point.channels.advance_sound _ _ _ _ sound.2⟩

def Checkpoint.trace (initial : Checkpoint) (stages : List Stage) : List Checkpoint :=
  stages.scanl Checkpoint.advance initial

theorem Checkpoint.trace_sound {initial : Checkpoint} (sound : initial.Sound) (stages : List Stage) :
    ∀ point ∈ initial.trace stages, point.Sound := by
  induction stages generalizing initial with
  | nil => simpa [Checkpoint.trace] using sound
  | cons stage rest later =>
    intro point member
    simp only [Checkpoint.trace, List.scanl_cons, List.singleton_append, List.mem_cons] at member
    rcases member with rfl | after
    · exact sound
    · exact later (Checkpoint.advance_sound sound stage) point after

/-- The reference history is generated only from the approved model rows and
the independently selected initial state. -/
theorem Checkpoint.trace_reference (initial : Checkpoint) (stages : List Stage) :
    (initial.trace stages).map Checkpoint.reference =
      (stages.map Stage.model).scanl (fun previous model => model.exact previous) initial.reference := by
  induction stages generalizing initial with
  | nil => simp [Checkpoint.trace]
  | cons stage rest later =>
    simp only [Checkpoint.trace, List.scanl_cons, List.singleton_append, List.map_cons,
      List.cons.injEq, true_and]
    exact later (initial.advance stage)

open GeoLean.General (SourceIndex)

structure StageKey where
  model : SourceIndex
  exchange : SourceIndex
  start : ℚ
  finish : ℚ
  deriving DecidableEq

def ClockPath (start finish : ℚ) : List StageKey → Prop
  | [] => start = finish
  | stage :: rest => stage.start = start ∧ stage.start < stage.finish ∧ ClockPath stage.finish finish rest

instance (start finish : ℚ) (stages : List StageKey) : Decidable (ClockPath start finish stages) := by
  induction stages generalizing start with
  | nil =>
    change Decidable (start = finish)
    infer_instance
  | cons stage rest previous =>
    letI := previous stage.finish
    change Decidable (stage.start = start ∧ stage.start < stage.finish ∧ ClockPath stage.finish finish rest)
    infer_instance

theorem ClockPath.ordered {start finish : ℚ} {stages : List StageKey} (clock : ClockPath start finish stages) :
    start ≤ finish := by
  induction stages generalizing start with
  | nil => exact (show start = finish from clock).le
  | cons stage rest next =>
    obtain ⟨rfl, ordered, tail⟩ := clock
    exact ordered.le.trans (next tail)

structure Declaration where
  key : StageKey
  model : Model

structure RecordedStage where
  key : StageKey
  observed : Observation

structure Selection where
  clock : SourceIndex
  initialOriginal : SourceIndex
  initialReference : State
  start : ℚ
  finish : ℚ
  maximumStages : Nat
  declarations : List Declaration

structure Originals where
  clock : SourceIndex
  initialSource : SourceIndex
  initialField : State
  stages : List RecordedStage

def Selection.Aligned (selected : Selection) (original : Originals) : Prop :=
  original.clock = selected.clock ∧ original.initialSource = selected.initialOriginal ∧
    original.stages.map RecordedStage.key = selected.declarations.map Declaration.key

instance (selected : Selection) (original : Originals) : Decidable (selected.Aligned original) := by
  unfold Selection.Aligned
  infer_instance

def Selection.AdmittedHorizon (selected : Selection) : Prop :=
  0 < selected.declarations.length ∧ selected.declarations.length ≤ selected.maximumStages

instance (selected : Selection) : Decidable selected.AdmittedHorizon := by
  unfold Selection.AdmittedHorizon
  infer_instance

private def pairStages (declared : List Declaration) (recorded : List RecordedStage) : List Stage :=
  declared.zipWith (fun planned original => ⟨planned.model, original.observed⟩) recorded

private theorem paired_models {declared : List Declaration} {recorded : List RecordedStage}
    (complete : declared.length = recorded.length) :
    (pairStages declared recorded).map Stage.model = declared.map Declaration.model := by
  induction declared generalizing recorded with
  | nil => simp [pairStages]
  | cons first rest next =>
    cases recorded with
    | nil => simp at complete
    | cons entry tail =>
      have sameLength : rest.length = tail.length := Nat.succ.inj complete
      simpa only [pairStages, List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and] using
        next sameLength

def Selection.trace (selected : Selection) (original : Originals) : List Checkpoint :=
  (Checkpoint.start selected.initialReference original.initialField).trace
    (pairStages selected.declarations original.stages)

inductive Failure where
  | originalMismatch
  | horizonOutsideSelection
  | invalidClockPath
  | reportMismatch
  | amplifiedBudgetExceeded
  deriving DecidableEq, Repr

structure AlignedHistory (selected : Selection) (original : Originals) : Type where
  aligned : selected.Aligned original
  horizon : selected.AdmittedHorizon
  clock : ClockPath selected.start selected.finish (selected.declarations.map Declaration.key)

def checkAlignment (selected : Selection) (original : Originals) :
    Except Failure (AlignedHistory selected original) :=
  if aligned : selected.Aligned original then
    if horizon : selected.AdmittedHorizon then
      if clock : ClockPath selected.start selected.finish (selected.declarations.map Declaration.key) then
        .ok ⟨aligned, horizon, clock⟩
      else .error .invalidClockPath
    else .error .horizonOutsideSelection
  else .error .originalMismatch

theorem AlignedHistory.reference_exact {selected original} (history : AlignedHistory selected original) :
    (selected.trace original).map Checkpoint.reference =
      (selected.declarations.map Declaration.model).scanl (fun previous model => model.exact previous)
        selected.initialReference := by
  have length : selected.declarations.length = original.stages.length := by
    simpa using congrArg List.length history.aligned.2.2.symm
  unfold Selection.trace
  rw [Checkpoint.trace_reference, paired_models length]
  rfl

theorem AlignedHistory.all_checkpoints {selected original} (_history : AlignedHistory selected original) :
    ∀ point ∈ selected.trace original, point.Sound :=
  Checkpoint.trace_sound (Checkpoint.start_sound _ _) _

def WithinBudget (trace : List Checkpoint) (maximum : State) : Prop :=
  ∀ point ∈ trace, ∀ i, point.channels.total i ≤ maximum i

instance (trace : List Checkpoint) (maximum : State) : Decidable (WithinBudget trace maximum) := by
  unfold WithinBudget
  infer_instance

structure CheckedHistory (selected : Selection) (original : Originals) (maximum : State)
    (reported : List Checkpoint) : Type where
  inputs : AlignedHistory selected original
  original_trace : reported = selected.trace original
  within_budget : WithinBudget reported maximum

/-- A finite-history claim explicitly accepts the observed amplification against
the selected budget and must retain every channel at every checkpoint. -/
def check (selected : Selection) (original : Originals) (maximum : State)
    (reported : List Checkpoint) : Except Failure (CheckedHistory selected original maximum reported) :=
  match checkAlignment selected original with
  | .error failure => .error failure
  | .ok inputs =>
    if unchanged : reported = selected.trace original then
      if bounded : WithinBudget reported maximum then
        .ok ⟨inputs, unchanged, bounded⟩
      else .error .amplifiedBudgetExceeded
    else .error .reportMismatch

theorem CheckedHistory.claim_sound {selected original maximum reported}
    (history : CheckedHistory selected original maximum reported) :
    (reported.map Checkpoint.reference =
      (selected.declarations.map Declaration.model).scanl (fun previous model => model.exact previous)
        selected.initialReference) ∧
    ∀ point ∈ reported, point.channels.Nonnegative ∧
      ∀ i, |point.candidate i - point.reference i| ≤ point.channels.total i ∧
        point.channels.total i ≤ maximum i := by
  refine ⟨history.original_trace ▸ history.inputs.reference_exact, fun point member => ?_⟩
  have sound := history.inputs.all_checkpoints point (history.original_trace ▸ member)
  exact ⟨sound.1, fun i => ⟨sound.2 i, history.within_budget point member i⟩⟩

#print axioms Model.exact_iff
#print axioms Model.amplify_mono
#print axioms Model.step_bound
#print axioms Channels.start_nonnegative
#print axioms Channels.advance_nonnegative
#print axioms Channels.advance_sound
#print axioms Checkpoint.start_sound
#print axioms Checkpoint.advance_sound
#print axioms Checkpoint.trace_sound
#print axioms Checkpoint.trace_reference
#print axioms ClockPath.ordered
#print axioms AlignedHistory.reference_exact
#print axioms AlignedHistory.all_checkpoints
#print axioms CheckedHistory.claim_sound

end GeoLean.Dynamics.CoupledExchangeHistory
