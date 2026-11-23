import GeoLean.UQ.PartitionedDualIntegrable
import GeoLean.UQ.PartitionedDualWitness
import GeoLean.Statistics.StatisticalProgramReplay

/-! Bounded original-byte replay of one continuous fixed-moment dual certificate.
The host authenticates the separately measured SHA-256 references. -/
namespace GeoLean.UQ.PartitionedDualSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.UQ.PartitionedDualDomain (Cell Partition)
open GeoLean.UQ.PartitionedDualBound (Profile)
open GeoLean.UQ.PartitionedDualIntegrable (AllMomentLawsUpper all_moment_laws)
open GeoLean.UQ.PartitionedDualWitness (Atom Witness Attained)
open GeoLean.Wire

structure Selection where
  candidate : SourceIndex
  model : SourceIndex
  law : SourceIndex
  witness : SourceIndex
  maximumUpper : ℚ
  maximumGap : ℚ
  deriving DecidableEq

structure Model where
  candidate : SourceIndex
  partition : Partition

structure Law where
  model : SourceIndex
  domain : ForwardSource.Interval
  moment : ForwardSource.Affine
  target : ℚ

structure Feasible where
  model : SourceIndex
  law : SourceIndex
  witness : Witness

structure Projection where
  dualUpper : ℚ
  feasible : ℚ
  gap : ℚ
  endToEndUpper : ℚ
  deriving DecidableEq

structure Report where
  selection : Selection
  dual : ForwardSource.Affine
  numericalRadius : ℚ
  result : Projection

private abbrev Object := List (String × Value)

private def reference? (fields : Object) (key : String) : Option SourceIndex :=
  Fields.field? fields key >>= decodeSourceReference

private def rational? (bits : ℕ) (fields : Object) (key : String) : Option ℚ :=
  Fields.field? fields key >>= Fields.rational? bits

def decodeSelection (bits : ℕ) (value : Value) : Option Selection := do
  let fields ← Fields.object? ["format", "profile", "candidate", "model", "law", "witness",
    "maximum_upper", "maximum_gap"] value
  Fields.literal? "geolean-partitioned-dual-request/1" (← Fields.field? fields "format")
  Fields.literal? "partitioned-global-dual" (← Fields.field? fields "profile")
  return ⟨← reference? fields "candidate", ← reference? fields "model", ← reference? fields "law",
    ← reference? fields "witness", ← rational? bits fields "maximum_upper", ← rational? bits fields "maximum_gap"⟩

private def cell? (bits : ℕ) (value : Value) : Option Cell := do
  let fields ← Fields.object? ["original", "domain", "objective"] value
  return ⟨← reference? fields "original", ← ForwardSource.decodeInterval bits (← Fields.field? fields "domain"),
    ← RobustSource.decodeQuadratic bits (← Fields.field? fields "objective")⟩

def decodeModel (bits : ℕ) (value : Value) : Option Model := do
  let fields ← Fields.object? ["format", "candidate", "domain", "cells"] value
  Fields.literal? "geolean-piecewise-quadratic-model/1" (← Fields.field? fields "format")
  return ⟨← reference? fields "candidate", ⟨← ForwardSource.decodeDomain bits (← Fields.field? fields "domain"),
    ← Fields.array? (cell? bits) (← Fields.field? fields "cells")⟩⟩

def decodeLaw (bits : ℕ) (value : Value) : Option Law := do
  let fields ← Fields.object? ["format", "family", "model", "domain", "moment", "target"] value
  Fields.literal? "geolean-continuous-moment-class/1" (← Fields.field? fields "format")
  Fields.literal? "all_probability_laws_fixed_affine_moment" (← Fields.field? fields "family")
  return ⟨← reference? fields "model", ← ForwardSource.decodeDomain bits (← Fields.field? fields "domain"),
    ← RobustSource.decodeMoment bits (← Fields.field? fields "moment"), ← rational? bits fields "target"⟩

private def atom? (bits : ℕ) (value : Value) : Option Atom := do
  let fields ← Fields.object? ["original", "point", "weight", "cell", "value"] value
  return ⟨← reference? fields "original", ← rational? bits fields "point", ← rational? bits fields "weight",
    ← reference? fields "cell", ← rational? bits fields "value"⟩

def decodeWitness (bits : ℕ) (value : Value) : Option Feasible := do
  let fields ← Fields.object? ["format", "model", "law", "atoms", "feasible", "gap"] value
  Fields.literal? "geolean-partitioned-dual-witness/1" (← Fields.field? fields "format")
  return ⟨← reference? fields "model", ← reference? fields "law",
    ⟨← Fields.array? (atom? bits) (← Fields.field? fields "atoms"),
      ← rational? bits fields "feasible", ← rational? bits fields "gap"⟩⟩

private def projection? (bits : ℕ) (value : Value) : Option Projection := do
  let fields ← Fields.object? ["dual_upper", "feasible", "gap", "end_to_end_upper"] value
  return ⟨← rational? bits fields "dual_upper", ← rational? bits fields "feasible",
    ← rational? bits fields "gap", ← rational? bits fields "end_to_end_upper"⟩

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "selected", "dual", "numerical_radius", "result"] value
  Fields.literal? "geolean-partitioned-dual-report/1" (← Fields.field? fields "format")
  return ⟨← decodeSelection bits (← Fields.field? fields "selected"),
    ← RobustSource.decodeMoment bits (← Fields.field? fields "dual"), ← rational? bits fields "numerical_radius",
    ← projection? bits (← Fields.field? fields "result")⟩

structure Originals where
  request : List UInt8
  model : List UInt8
  law : List UInt8
  witness : List UInt8
  report : List UInt8

structure Pins where
  candidate : SourceIndex
  request : SourceIndex
  model : SourceIndex
  law : SourceIndex
  witness : SourceIndex
  report : SourceIndex

def Pins.Binds (pins : Pins) (originals : Originals) (selected : Selection) : Prop :=
  pins.candidate = selected.candidate ∧ pins.model = selected.model ∧
    pins.law = selected.law ∧ pins.witness = selected.witness ∧
    [pins.candidate.digest, pins.request.digest, pins.model.digest, pins.law.digest, pins.witness.digest,
      pins.report.digest].Nodup ∧
    pins.request.bytes = originals.request.length ∧ pins.model.bytes = originals.model.length ∧
    pins.law.bytes = originals.law.length ∧ pins.witness.bytes = originals.witness.length ∧
    pins.report.bytes = originals.report.length

instance (pins : Pins) (originals : Originals) (selected : Selection) :
    Decidable (pins.Binds originals selected) := by
  unfold Pins.Binds
  infer_instance

private abbrev Decoded {α : Type} (decode : Value → Option α) (bytes : List UInt8) (limits : Limits) :=
  {document : α // Fields.decodeBytes decode bytes limits = some document}

structure Documents (originals : Originals) (limits : Limits) (bits : ℕ) where
  request : Decoded (decodeSelection bits) originals.request limits
  model : Decoded (decodeModel bits) originals.model limits
  law : Decoded (decodeLaw bits) originals.law limits
  witness : Decoded (decodeWitness bits) originals.witness limits
  report : Decoded (decodeReport bits) originals.report limits

variable {originals : Originals} {limits : Limits} {bits : ℕ}

def Documents.SameScope (docs : Documents originals limits bits) : Prop :=
  docs.report.val.selection = docs.request.val ∧
    docs.model.val.candidate = docs.request.val.candidate ∧ docs.law.val.model = docs.request.val.model ∧
    docs.law.val.domain = docs.model.val.partition.domain ∧
    docs.witness.val.model = docs.request.val.model ∧ docs.witness.val.law = docs.request.val.law

instance (docs : Documents originals limits bits) : Decidable docs.SameScope := by
  unfold Documents.SameScope
  infer_instance

def Documents.profile (docs : Documents originals limits bits) : Profile :=
  ⟨docs.model.val.partition, docs.law.val.moment, docs.law.val.target, docs.report.val.dual,
    docs.report.val.numericalRadius⟩

def Documents.project (docs : Documents originals limits bits) : Projection :=
  ⟨docs.profile.dualUpper, docs.witness.val.witness.feasible, docs.witness.val.witness.gap, docs.profile.reportedUpper⟩

def Documents.WithinCeilings (docs : Documents originals limits bits) : Prop :=
  docs.project.endToEndUpper ≤ docs.request.val.maximumUpper ∧ docs.project.gap ≤ docs.request.val.maximumGap

instance (docs : Documents originals limits bits) : Decidable docs.WithinCeilings := by
  unfold Documents.WithinCeilings
  infer_instance

structure Certificate (originals : Originals) (pins : Pins) (limits : Limits) (bits : ℕ) where
  docs : Documents originals limits bits
  original_identities : pins.Binds originals docs.request.val
  scope_exact : docs.SameScope
  exact_dual : docs.profile.Valid
  exact_witness : docs.witness.val.witness.Valid docs.profile
  exact_result : docs.report.val.result = docs.project
  ceilings : docs.WithinCeilings

inductive Failure where
  | requestRejected
  | modelRejected
  | lawRejected
  | witnessRejected
  | reportRejected
  | originalMismatch
  | scopeMismatch
  | invalidPartition
  | invalidDual
  | invalidWitness
  | projectionMismatch
  | ceilingExceeded
  deriving DecidableEq, Repr

private def requireDecode {α : Type} (failure : Failure) (decode : Value → Option α)
    (bytes : List UInt8) (limits : Limits) : Except Failure (Decoded decode bytes limits) :=
  match exact : Fields.decodeBytes decode bytes limits with
  | none => .error failure
  | some document => .ok ⟨document, exact⟩

def replay (originals : Originals) (pins : Pins) (limits : Limits) (bits : ℕ) :
    Except Failure (Certificate originals pins limits bits) := do
  let request ← requireDecode .requestRejected (decodeSelection bits) originals.request limits
  if identities : pins.Binds originals request.val then
    let model ← requireDecode .modelRejected (decodeModel bits) originals.model limits
    let law ← requireDecode .lawRejected (decodeLaw bits) originals.law limits
    let witness ← requireDecode .witnessRejected (decodeWitness bits) originals.witness limits
    let report ← requireDecode .reportRejected (decodeReport bits) originals.report limits
    let docs : Documents originals limits bits := ⟨request, model, law, witness, report⟩
    if scopeExact : docs.SameScope then
      if validPartition : docs.profile.partition.Valid then
        if bound : 0 ≤ docs.profile.numericalRadius ∧ ∀ cell ∈ docs.profile.partition.cells,
            cell.interval.lower ≤ cell.interval.upper ∧
              (PartitionedDualBound.residual cell docs.profile.moment docs.profile.dual).NonnegativeOn
                cell.interval.lower cell.interval.upper then
          if feasible : docs.witness.val.witness.Valid docs.profile then
            if projection : docs.report.val.result = docs.project then
              if ceilings : docs.WithinCeilings then
                .ok ⟨docs, identities, scopeExact, ⟨validPartition, bound⟩, feasible, projection, ceilings⟩
              else .error .ceilingExceeded
            else .error .projectionMismatch
          else .error .invalidWitness
        else .error .invalidDual
      else .error .invalidPartition
    else .error .scopeMismatch
  else .error .originalMismatch

def OriginalDocument {α : Type} (decode : Value → Option α) (bytes : List UInt8) (limits : Limits)
    (document : α) : Prop :=
  ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧ decode value = some document

variable {pins : Pins}

theorem Certificate.original_documents (checked : Certificate originals pins limits bits) :
    OriginalDocument (decodeSelection bits) originals.request limits checked.docs.request.val ∧
      OriginalDocument (decodeModel bits) originals.model limits checked.docs.model.val ∧
      OriginalDocument (decodeLaw bits) originals.law limits checked.docs.law.val ∧
      OriginalDocument (decodeWitness bits) originals.witness limits checked.docs.witness.val ∧
      OriginalDocument (decodeReport bits) originals.report limits checked.docs.report.val :=
  ⟨Fields.decodeBytes_sound checked.docs.request.property, Fields.decodeBytes_sound checked.docs.model.property,
    Fields.decodeBytes_sound checked.docs.law.property, Fields.decodeBytes_sound checked.docs.witness.property,
    Fields.decodeBytes_sound checked.docs.report.property⟩

theorem Certificate.requested_global_bound (checked : Certificate originals pins limits bits) :
    AllMomentLawsUpper checked.docs.profile (checked.docs.report.val.result.dualUpper : ℝ) ∧
      AllMomentLawsUpper checked.docs.profile (checked.docs.report.val.result.endToEndUpper : ℝ) ∧
      AllMomentLawsUpper checked.docs.profile (checked.docs.request.val.maximumUpper : ℝ) ∧
      Attained checked.docs.profile checked.docs.report.val.result.feasible ∧
      checked.docs.report.val.result.gap ≤ checked.docs.request.val.maximumGap := by
  rw [checked.exact_result]
  have dual := all_moment_laws (Profile.global_upper checked.exact_dual)
  have expanded := all_moment_laws (Profile.expanded_upper checked.exact_dual)
  have ceiling : (checked.docs.profile.reportedUpper : ℝ) ≤ checked.docs.request.val.maximumUpper := by
    exact_mod_cast checked.ceilings.1
  refine ⟨dual, expanded, fun law _ moment => (expanded law moment).trans ceiling,
    Witness.attains_feasible_value checked.exact_witness, checked.ceilings.2⟩

theorem Certificate.requested_optimum (checked : Certificate originals pins limits bits)
    (zero : checked.docs.report.val.result.gap = 0) :
    Attained checked.docs.profile checked.docs.report.val.result.feasible ∧
      AllMomentLawsUpper checked.docs.profile (checked.docs.report.val.result.feasible : ℝ) := by
  rw [checked.exact_result] at zero ⊢
  obtain ⟨attained, upper⟩ := Witness.zero_gap_is_attained_optimum checked.exact_witness checked.exact_dual zero
  exact ⟨attained, all_moment_laws upper⟩

#print axioms Certificate.original_documents
#print axioms Certificate.requested_global_bound
#print axioms Certificate.requested_optimum

end GeoLean.UQ.PartitionedDualSource
