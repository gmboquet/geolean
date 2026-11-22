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
    selected.totalWeight = 1 ∧ selected.IndependentShape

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
  have shape := valid.2.2.2.2.2.2.2
  simpa only [Declaration.IndependentShape, declared] using shape

#print axioms Partitions.held_out_excludes_preparation
#print axioms Declaration.exact_stream
#print axioms Declaration.selected_input_is_held_out
#print axioms Declaration.independence_requires_distinct_registered_streams

end GeoLean.Statistics.StatisticalProgram
