import GeoLean.Validation.CoDatumFloodCalibration
import GeoLean.Validation.RegisteredAllowanceEvaluation

/-! An observation slot names the original reserved water or bed reading,
and matches the same patch and calibration as the prospective survey.
Previously used observation groups cannot enter the held-out projection. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open RegisteredAllowanceOriginals (groupsDisjoint groupsDisjoint_sound)

structure Reservation where
  support : SourceIndex
  calibration : SourceIndex
  keys : Pair SourceIndex
  deriving DecidableEq

structure Partition where
  scope : SurveyScope
  method : SourceIndex
  frozenAt : ℕ
  reservations : List Reservation
  priorKeys : List SourceIndex
  priorReadingSources : List SourceIndex

def Partition.heldOutKeys (partition : Partition) : List SourceIndex :=
  partition.reservations.flatMap (fun slot => [slot.keys.water, slot.keys.bed])

private def reservation? (value : Value) : Option Reservation := do
  let fields ← Fields.object? ["support", "calibration", "water_key", "bed_key"] value
  return ⟨← ref? fields "support", ← ref? fields "calibration",
    ⟨← ref? fields "water_key", ← ref? fields "bed_key"⟩⟩

def decodePartition (value : Value) : Option Partition := do
  let fields ← Fields.object? ["format", "scope", "method", "frozen_at", "reservations", "prior_keys", "prior_readings"] value
  Fields.literal? "geolean-codatum-flood-partition/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "method",
    ← Fields.field? fields "frozen_at" >>= second?,
    ← Fields.field? fields "reservations" >>= Fields.array? reservation?,
    ← Fields.field? fields "prior_keys" >>= Fields.array? decodeSourceReference,
    ← Fields.field? fields "prior_readings" >>= Fields.array? decodeSourceReference⟩

structure CheckedPartition {selected : PlanSelection} {planBytes : Document} {limits : Limits}
    (plan : CheckedPlan selected planBytes limits) (original : Document) where
  decoded : Decoded decodePartition original limits
  exact_original : original.Binds selected.partition
  same_context : decoded.val.scope = selected.scope ∧ decoded.val.method = selected.method
  before_adoption : decoded.val.frozenAt ≤ selected.adoptedAt
  exact_roster : decoded.val.reservations.map (fun slot => (slot.support, slot.calibration)) =
    plan.decoded.val.patches.map (fun patch => (patch.support, patch.calibration))
  no_previous : groupsDisjoint decoded.val.heldOutKeys decoded.val.priorKeys = true

inductive PartitionFailure
  | originalMismatch
  | partitionRejected
  | scopeMismatch
  | latePartition
  | wrongRoster
  | previousExposure
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : PartitionFailure) :
    Except PartitionFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkPartition {selected planBytes limits} (plan : CheckedPlan selected planBytes limits)
    (original : Document) : Except PartitionFailure (CheckedPartition plan original) := do
  let bound ← require (original.Binds selected.partition) .originalMismatch
  let decoded ← (match exact : Fields.decodeBytes decodePartition original.contents limits with
    | none => .error .partitionRejected
    | some partition => .ok ⟨partition, exact⟩ : Except PartitionFailure (Decoded decodePartition original limits))
  let context ← require (decoded.val.scope = selected.scope ∧ decoded.val.method = selected.method) .scopeMismatch
  let time ← require (decoded.val.frozenAt ≤ selected.adoptedAt) .latePartition
  let roster ← require (decoded.val.reservations.map (fun slot => (slot.support, slot.calibration)) =
    plan.decoded.val.patches.map (fun patch => (patch.support, patch.calibration))) .wrongRoster
  let separate ← require (groupsDisjoint decoded.val.heldOutKeys decoded.val.priorKeys = true) .previousExposure
  return ⟨decoded, bound.down, context.down, time.down, roster.down, separate.down⟩

theorem CheckedPartition.excluded_originals {selected planBytes limits} {plan : CheckedPlan selected planBytes limits}
    {original} (checked : CheckedPartition plan original) :
    List.Disjoint (checked.decoded.val.heldOutKeys.map SourceIndex.digest)
      (checked.decoded.val.priorKeys.map SourceIndex.digest) :=
  groupsDisjoint_sound checked.no_previous

#print axioms CheckedPartition.excluded_originals

end GeoLean.Validation.CoDatumFloodObservation
