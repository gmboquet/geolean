import GeoLean.Statistics.JointProxyInference
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Frozen statistical program scope, random origins and ordered ensemble weights. -/
namespace GeoLean.Statistics.StatisticalProgram

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Measures (Ty)
open GeoLean.Statistics.JointProxyInference (Band)

inductive TargetKind where
  | ensembleMean
  | sequentialEvaluation
  deriving DecidableEq, Repr

structure Scope where
  program : SourceIndex
  candidate : SourceIndex
  law : SourceIndex
  estimand : SourceIndex
  method : SourceIndex
  kind : TargetKind
  outputType : Ty
  deriving DecidableEq

structure Partitions where
  fitting : List SourceIndex
  calibration : List SourceIndex
  heldOut : List SourceIndex
  deriving DecidableEq

def Partitions.Valid (partitions : Partitions) : Prop :=
  partitions.heldOut ≠ [] ∧ ((partitions.fitting ++ partitions.calibration) ++ partitions.heldOut).Nodup

instance (partitions : Partitions) : Decidable partitions.Valid := by
  unfold Partitions.Valid
  infer_instance

theorem Partitions.held_out_excludes_preparation {partitions : Partitions} (valid : partitions.Valid) :
    (partitions.fitting ++ partitions.calibration).Disjoint partitions.heldOut :=
  List.disjoint_of_nodup_append valid.2

inductive Dependence where
  | joint (warrant : SourceIndex)
  | independent (productLawWarrant : SourceIndex)
  deriving DecidableEq

inductive Stopping where
  | fixed (original : SourceIndex)
  | registered (filtration rule timeUniformWarrant : SourceIndex)
  deriving DecidableEq

structure Stream where
  original : SourceIndex
  origin : SourceIndex
  generator : SourceIndex
  initialState : SourceIndex
  deriving DecidableEq

def Stream.Compatible (first second : Stream) : Prop :=
  first.origin = second.origin → first.generator = second.generator ∧ first.initialState = second.initialState

instance (first second : Stream) : Decidable (first.Compatible second) := by
  unfold Stream.Compatible
  infer_instance

structure Slot where
  original : SourceIndex
  stream : SourceIndex
  drawOrdinal : ℕ
  input : SourceIndex
  weight : ℚ
  fallback : Band
  deriving DecidableEq

def Slot.coordinate (slot : Slot) : SourceIndex × ℕ := (slot.stream, slot.drawOrdinal)

structure Declaration where
  originals : Scope
  partitions : Partitions
  dependence : Dependence
  stopping : Stopping
  frozenAt : ℕ
  streams : List Stream
  slots : List Slot
  deriving DecidableEq

def Declaration.streamOriginals (selected : Declaration) : List SourceIndex :=
  selected.streams.map Stream.original

def Declaration.streamOrigins (selected : Declaration) : List SourceIndex :=
  selected.streams.map Stream.origin

def Declaration.coordinates (selected : Declaration) : List (SourceIndex × ℕ) :=
  selected.slots.map Slot.coordinate

def Declaration.totalWeight (selected : Declaration) : ℚ :=
  (selected.slots.map Slot.weight).sum

def Declaration.IndependentShape (selected : Declaration) : Prop :=
  match selected.dependence with
  | .joint _ => True
  | .independent _ => selected.streamOrigins.Nodup ∧ selected.coordinates.Nodup

instance (selected : Declaration) : Decidable selected.IndependentShape := by
  unfold Declaration.IndependentShape
  split <;> infer_instance

def Declaration.Valid (selected : Declaration) : Prop :=
  selected.originals.outputType.Valid ∧ selected.partitions.Valid ∧
    selected.streamOriginals.Nodup ∧ selected.slots ≠ [] ∧ (selected.slots.map Slot.original).Nodup ∧
    (∀ slot ∈ selected.slots, slot.stream ∈ selected.streamOriginals ∧ slot.input ∈ selected.partitions.heldOut ∧
      0 ≤ slot.weight ∧ slot.fallback.Ordered) ∧
    selected.totalWeight = 1 ∧ selected.IndependentShape ∧ selected.streams.Pairwise Stream.Compatible

instance (selected : Declaration) : Decidable selected.Valid := by
  unfold Declaration.Valid
  infer_instance

theorem Declaration.exact_stream {selected : Declaration} (valid : selected.Valid)
    {slot : Slot} (enrolled : slot ∈ selected.slots) :
    ∃! stream, stream ∈ selected.streams ∧ stream.original = slot.stream := by
  have reference := (valid.2.2.2.2.2.1 slot enrolled).1
  obtain ⟨stream, present, exactOriginal⟩ := List.mem_map.mp reference
  refine ⟨stream, ⟨present, exactOriginal⟩, ?_⟩
  intro other matchOriginal
  exact List.inj_on_of_nodup_map valid.2.2.1 matchOriginal.1 present (matchOriginal.2.trans exactOriginal.symm)

theorem Declaration.selected_input_is_held_out {selected : Declaration} (valid : selected.Valid)
    {slot : Slot} (enrolled : slot ∈ selected.slots) :
    slot.input ∈ selected.partitions.heldOut ∧ slot.input ∉ selected.partitions.fitting ++ selected.partitions.calibration := by
  have role := (valid.2.2.2.2.2.1 slot enrolled).2.1
  exact ⟨role, fun reused => Partitions.held_out_excludes_preparation valid.2.1 reused role⟩

theorem Declaration.independence_requires_distinct_registered_streams {selected : Declaration}
    (valid : selected.Valid) {warrant : SourceIndex} (declared : selected.dependence = .independent warrant) :
    selected.streamOrigins.Nodup ∧ selected.coordinates.Nodup := by
  have shape := valid.2.2.2.2.2.2.2.1
  simpa only [Declaration.IndependentShape, declared] using shape

theorem Declaration.aliases_share_generator_and_initial_state {selected : Declaration} (valid : selected.Valid) :
    selected.streams.Pairwise Stream.Compatible :=
  valid.2.2.2.2.2.2.2.2

inductive FailureReason where
  | numerical
  | timeout
  | unavailableInput
  deriving DecidableEq, Repr

structure Capture where
  original : SourceIndex
  openedAt : ℕ
  availableAt : ℕ
  beforeState : SourceIndex
  afterState : Option SourceIndex
  draw : Option SourceIndex
  deriving DecidableEq

inductive Outcome where
  | completed (capture : Capture) (band : Band)
  | failed (capture : Capture) (reason : FailureReason)
  | pending
  deriving DecidableEq

def Outcome.capture : Outcome → Option Capture
  | .completed capture _ | .failed capture _ => some capture
  | .pending => none

def Outcome.issued : Outcome → Bool
  | .completed .. => true
  | _ => false

def Outcome.Valid : Outcome → Prop
  | .completed capture band => band.Ordered ∧ capture.afterState.isSome = true ∧ capture.draw.isSome = true
  | _ => True

instance (outcome : Outcome) : Decidable outcome.Valid := by
  cases outcome <;> unfold Outcome.Valid <;> infer_instance

structure Row where
  slot : Slot
  streamOrigin : SourceIndex
  generator : SourceIndex
  outcome : Outcome
  deriving DecidableEq

def Row.band (row : Row) : Band :=
  match row.outcome with
  | .completed _ band => band
  | .failed .. | .pending => row.slot.fallback

def Row.Valid (row : Row) (selected : Declaration) (decisionAt : ℕ) : Prop :=
  row.outcome.Valid ∧
    ∃ stream ∈ selected.streams, stream.original = row.slot.stream ∧ stream.origin = row.streamOrigin ∧
      stream.generator = row.generator ∧
      (∀ capture ∈ row.outcome.capture.toList,
        selected.frozenAt < capture.openedAt ∧ capture.openedAt ≤ capture.availableAt ∧
        capture.availableAt ≤ decisionAt ∧ (row.slot.drawOrdinal = 0 → capture.beforeState = stream.initialState))

instance (row : Row) (selected : Declaration) (decisionAt : ℕ) : Decidable (row.Valid selected decisionAt) := by
  unfold Row.Valid
  infer_instance

private def optionalAgreement (left right : Option SourceIndex) : Prop :=
  ∀ first ∈ left.toList, ∀ second ∈ right.toList, first = second

instance (left right : Option SourceIndex) : Decidable (optionalAgreement left right) := by
  unfold optionalAgreement
  infer_instance

def Row.Agrees (first second : Row) : Prop :=
  first.streamOrigin = second.streamOrigin → first.slot.drawOrdinal = second.slot.drawOrdinal →
    ∀ left ∈ first.outcome.capture.toList, ∀ right ∈ second.outcome.capture.toList,
      left.beforeState = right.beforeState ∧ optionalAgreement left.afterState right.afterState ∧
        optionalAgreement left.draw right.draw

instance (first second : Row) : Decidable (first.Agrees second) := by
  unfold Row.Agrees
  infer_instance

def Row.Advances (first second : Row) : Prop :=
  ∀ left ∈ first.outcome.capture.toList, ∀ right ∈ second.outcome.capture.toList,
    left.openedAt ≤ right.openedAt ∧
      (first.streamOrigin = second.streamOrigin → first.slot.drawOrdinal + 1 = second.slot.drawOrdinal →
        left.afterState = some right.beforeState ∧ left.availableAt ≤ right.openedAt)

instance (first second : Row) : Decidable (first.Advances second) := by
  unfold Row.Advances
  infer_instance

theorem Row.Advances.state_continues_across_aliases {first second : Row} (advances : first.Advances second)
    {left right : Capture} (firstCapture : first.outcome.capture = some left)
    (secondCapture : second.outcome.capture = some right) (sameOrigin : first.streamOrigin = second.streamOrigin)
    (nextOrdinal : first.slot.drawOrdinal + 1 = second.slot.drawOrdinal) :
    left.afterState = some right.beforeState ∧ left.availableAt ≤ right.openedAt :=
  (advances left (by simp [firstCapture]) right (by simp [secondCapture])).2 sameOrigin nextOrdinal

structure Trace where
  originals : Scope
  stopping : Stopping
  attempted : ℕ
  decisionAt : ℕ
  issuedSlot : Option SourceIndex
  rows : List Row
  deriving DecidableEq

def Stopping.Prefix : Stopping → ℕ → ℕ → Prop
  | .fixed _, attempted, total => attempted = total
  | .registered .., attempted, total => attempted ≤ total

instance (stopping : Stopping) (attempted total : ℕ) : Decidable (stopping.Prefix attempted total) := by
  cases stopping <;> unfold Stopping.Prefix <;> infer_instance

def Trace.Issuable (trace : Trace) : Prop :=
  match trace.issuedSlot with
  | none => True
  | some original => ∃ row ∈ trace.rows, row.slot.original = original ∧ row.outcome.issued = true

instance (trace : Trace) : Decidable trace.Issuable := by
  unfold Trace.Issuable
  split <;> infer_instance

def Trace.Valid (selected : Declaration) (trace : Trace) : Prop :=
  trace.originals = selected.originals ∧ trace.stopping = selected.stopping ∧
    trace.rows.map Row.slot = selected.slots ∧ trace.stopping.Prefix trace.attempted selected.slots.length ∧
    (∀ row ∈ trace.rows.take trace.attempted, row.outcome.capture.isSome = true) ∧
    (∀ row ∈ trace.rows.drop trace.attempted, row.outcome = .pending) ∧
    (∀ row ∈ trace.rows, row.Valid selected trace.decisionAt) ∧
    trace.rows.Pairwise Row.Agrees ∧ trace.rows.Pairwise Row.Advances ∧ trace.Issuable ∧
    selected.frozenAt ≤ trace.decisionAt

instance (selected : Declaration) (trace : Trace) : Decidable (trace.Valid selected) := by
  unfold Trace.Valid
  infer_instance

theorem Trace.all_slots_retained {selected : Declaration} {trace : Trace} (valid : trace.Valid selected) :
    trace.rows.map Row.slot = selected.slots ∧ trace.rows.length = selected.slots.length :=
  ⟨valid.2.2.1, by simpa only [List.length_map] using congrArg List.length valid.2.2.1⟩

theorem Trace.exposure_precedes_decision {selected : Declaration} {trace : Trace}
    (valid : trace.Valid selected) {row : Row} (retained : row ∈ trace.rows)
    {capture : Capture} (observed : row.outcome.capture = some capture) :
    selected.frozenAt < capture.openedAt ∧ capture.availableAt ≤ trace.decisionAt := by
  obtain ⟨_, _, _, _, _, chronology⟩ := (valid.2.2.2.2.2.2.1 row retained).2
  have known := chronology capture (by simp [observed])
  exact ⟨known.1, known.2.2.1⟩

theorem Row.fallback_if_incomplete (row : Row) (noOutput : row.outcome.issued = false) :
    row.band = row.slot.fallback := by
  cases observed : row.outcome <;> simp [Row.band, observed, Outcome.issued] at noOutput ⊢

theorem Trace.pending_suffix_fallback {selected : Declaration} {trace : Trace}
    (valid : trace.Valid selected) {row : Row} (retained : row ∈ trace.rows.drop trace.attempted) :
    row.band = row.slot.fallback := by
  unfold Row.band
  rw [valid.2.2.2.2.2.1 row retained]

#print axioms Partitions.held_out_excludes_preparation
#print axioms Declaration.exact_stream
#print axioms Declaration.selected_input_is_held_out
#print axioms Declaration.independence_requires_distinct_registered_streams
#print axioms Declaration.aliases_share_generator_and_initial_state
#print axioms Row.Advances.state_continues_across_aliases
#print axioms Trace.all_slots_retained
#print axioms Trace.exposure_precedes_decision
#print axioms Row.fallback_if_incomplete
#print axioms Trace.pending_suffix_fallback

end GeoLean.Statistics.StatisticalProgram
