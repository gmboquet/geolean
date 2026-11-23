import GeoLean.Validation.CoDatumFloodCovariance
import GeoLean.Validation.CoDatumFloodMean
import GeoLean.Validation.SharedBiasOriginals

/-! The prospective Flooding R03 survey fixes one instantaneous support
and SI elevation and area coordinates. The separately selected observed
hydraulic run is matched after execution. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)

structure SurveyScope where
  candidate : SourceIndex
  model : SourceIndex
  mesh : SourceIndex
  targetMap : SourceIndex
  frame : SourceIndex
  datum : SourceIndex
  clock : SourceIndex
  time : ℚ
  wetDepth : ℚ
  deriving DecidableEq

structure Patch where
  support : SourceIndex
  area : ℚ
  resolution : ℚ
  calibration : SourceIndex
  deriving DecidableEq

structure Cell where
  name : String
  area : ℚ
  compareDepth : Bool
  patches : List Patch
  deriving DecidableEq

structure SurveyPlan where
  scope : SurveyScope
  adoptedAt : ℕ
  method : SourceIndex
  partition : SourceIndex
  cells : List Cell
  deriving DecidableEq

def Cell.Valid (cell : Cell) : Prop :=
  0 < cell.area ∧ cell.patches ≠ [] ∧ (cell.patches.map Patch.area).sum = cell.area ∧
    ∀ patch ∈ cell.patches, 0 < patch.area ∧ 0 < patch.resolution

instance (cell : Cell) : Decidable cell.Valid := by
  unfold Cell.Valid
  infer_instance

def SurveyPlan.patches (plan : SurveyPlan) : List Patch := plan.cells.flatMap Cell.patches

def SurveyPlan.Valid (plan : SurveyPlan) : Prop :=
  0 < plan.scope.wetDepth ∧ (plan.cells.any Cell.compareDepth) = true ∧
    (plan.cells.map Cell.name).Nodup ∧ (plan.patches.map (fun patch => patch.support.digest)).Nodup ∧
    ∀ cell ∈ plan.cells, cell.Valid

instance (plan : SurveyPlan) : Decidable plan.Valid := by
  unfold SurveyPlan.Valid
  infer_instance

abbrev number? := Fields.rational? 256
abbrev second? := Fields.natural? (2 ^ 63 - 1)

def scope? (value : Value) : Option SurveyScope := do
  let fields ← Fields.object? ["candidate", "model", "mesh", "target_map", "frame", "vertical_datum",
    "time_epoch", "time_s", "wet_depth_m", "elevation_unit", "area_unit"] value
  Fields.literal? "m" (← Fields.field? fields "elevation_unit")
  Fields.literal? "m2" (← Fields.field? fields "area_unit")
  return ⟨← ref? fields "candidate", ← ref? fields "model", ← ref? fields "mesh", ← ref? fields "target_map",
    ← ref? fields "frame", ← ref? fields "vertical_datum", ← ref? fields "time_epoch",
    ← Fields.field? fields "time_s" >>= number?, ← Fields.field? fields "wet_depth_m" >>= number?⟩

private def patch? (value : Value) : Option Patch := do
  let fields ← Fields.object? ["support", "area_m2", "resolution_m", "calibration"] value
  return ⟨← ref? fields "support", ← Fields.field? fields "area_m2" >>= number?,
    ← Fields.field? fields "resolution_m" >>= number?, ← ref? fields "calibration"⟩

private def cell? (value : Value) : Option Cell := do
  let fields ← Fields.object? ["name", "area_m2", "compare_depth", "patches"] value
  let .string name ← Fields.field? fields "name" | none
  let .bool compare ← Fields.field? fields "compare_depth" | none
  guard (!name.isEmpty)
  return ⟨name, ← Fields.field? fields "area_m2" >>= number?, compare,
    ← Fields.field? fields "patches" >>= Fields.array? patch?⟩

def decodePlan (value : Value) : Option SurveyPlan := do
  let fields ← Fields.object? ["format", "scope", "adopted_at", "method", "partition", "cells"] value
  Fields.literal? "geolean-codatum-flood-observation/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← Fields.field? fields "adopted_at" >>= second?,
    ← ref? fields "method", ← ref? fields "partition", ← Fields.field? fields "cells" >>= Fields.array? cell?⟩

/-- The verifier supplies these independently authenticated plan pins and
the accepted adoption time. The original supplies the full area roster. -/
structure PlanSelection where
  original : SourceIndex
  scope : SurveyScope
  adoptedAt : ℕ
  method : SourceIndex
  partition : SourceIndex

structure CheckedPlan (selected : PlanSelection) (original : Document) (limits : Limits) where
  decoded : Decoded decodePlan original limits
  exact_original : original.Binds selected.original
  same_selection : decoded.val.scope = selected.scope ∧ decoded.val.adoptedAt = selected.adoptedAt ∧
    decoded.val.method = selected.method ∧ decoded.val.partition = selected.partition
  valid : decoded.val.Valid

inductive PlanFailure
  | originalMismatch
  | planRejected
  | scopeMismatch
  | geometryRejected
  deriving DecidableEq, Repr

def preflightPlan (selected : PlanSelection) (original : Document) (limits : Limits) :
    Except PlanFailure (CheckedPlan selected original limits) := do
  let bound ← if exact : original.Binds selected.original
    then pure (PLift.up exact) else throw .originalMismatch
  let decoded ← (match exact : Fields.decodeBytes decodePlan original.contents limits with
    | none => .error .planRejected
    | some plan => .ok ⟨plan, exact⟩ : Except PlanFailure (Decoded decodePlan original limits))
  let scope ← if exact : decoded.val.scope = selected.scope ∧ decoded.val.adoptedAt = selected.adoptedAt ∧
      decoded.val.method = selected.method ∧ decoded.val.partition = selected.partition
    then pure (PLift.up exact) else throw .scopeMismatch
  let geometry ← if exact : decoded.val.Valid then pure (PLift.up exact) else throw .geometryRejected
  return ⟨decoded, bound.down, scope.down, geometry.down⟩

theorem CheckedPlan.cell_area {selected original limits} (checked : CheckedPlan selected original limits)
    {cell : Cell} (enrolled : cell ∈ checked.decoded.val.cells) :
    (cell.patches.map Patch.area).sum = cell.area ∧ ∀ patch ∈ cell.patches, 0 < patch.area ∧ 0 < patch.resolution :=
  (checked.valid.2.2.2.2 cell enrolled).2.2

#print axioms CheckedPlan.cell_area

end GeoLean.Validation.CoDatumFloodObservation
