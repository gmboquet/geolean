import GeoLean.Validation.DiscrepancyApplication
import GeoLean.Validation.SharedBiasOriginals

/-! Strict original-byte admission for adopted observation scopes and
independently selected discrepancy warrants. -/
namespace GeoLean.Validation.DiscrepancyTransferDocument

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded OriginalDocument band? ref?)
open DiscrepancyScope (Axis Location Scale Profile Observation)
open DiscrepancyWarrants (Kind Warrant)

def quantity? (value : Value) : Option DiscrepancyScope.Quantity := do
  let fields ← Fields.object? ["original", "unit", "spatial_frame", "time_frame"] value
  return ⟨← ref? fields "original", ← ref? fields "unit", ← ref? fields "spatial_frame", ← ref? fields "time_frame"⟩

private def axis? (bits : ℕ) (value : Value) : Option Axis := do
  let band ← band? bits value
  return ⟨band.1, band.2⟩

private def location? (bits : ℕ) (value : Value) : Option Location := do
  let fields ← Fields.object? ["x", "y", "time"] value
  return ⟨← axis? bits (← Fields.field? fields "x"), ← axis? bits (← Fields.field? fields "y"),
    ← axis? bits (← Fields.field? fields "time")⟩

private def scale? (bits : ℕ) (value : Value) : Option Scale := do
  let fields ← Fields.object? ["x", "y", "time", "operator"] value
  return ⟨← Fields.rational? bits (← Fields.field? fields "x"), ← Fields.rational? bits (← Fields.field? fields "y"),
    ← Fields.rational? bits (← Fields.field? fields "time"), ← ref? fields "operator"⟩

def profile? (bits : ℕ) (value : Value) : Option Profile := do
  let fields ← Fields.object? ["location", "scale", "regime"] value
  let .string regime ← Fields.field? fields "regime" | none
  guard (!regime.isEmpty)
  return ⟨← location? bits (← Fields.field? fields "location"), ← scale? bits (← Fields.field? fields "scale"), regime⟩

def kind? : Value → Option Kind
  | .string "validated-anchor" => some .validatedAnchor
  | .string "observed-location" => some .observedLocation
  | .string "extrapolation" => some .extrapolation
  | .string "changed-scale" => some .changedScale
  | .string "observed-regime" => some .observedRegime
  | .string "unobserved-regime" => some .unobservedRegime
  | _ => none

structure SelectedObservation where
  quantity : DiscrepancyScope.Quantity
  observation : Observation
  evidence : SourceIndex
  deriving DecidableEq

structure SelectedWarrant where
  warrant : Warrant
  evidence : SourceIndex
  deriving DecidableEq

def observation? (bits : ℕ) (index : SourceIndex) (value : Value) : Option SelectedObservation := do
  let fields ← Fields.object? ["format", "quantity", "scope", "evidence"] value
  Fields.literal? "geolean-validation-observation-scope/1" (← Fields.field? fields "format")
  return ⟨← quantity? (← Fields.field? fields "quantity"),
    ⟨← profile? bits (← Fields.field? fields "scope"), index⟩, ← ref? fields "evidence"⟩

def warrant? (bits : ℕ) (index : SourceIndex) (value : Value) : Option SelectedWarrant := do
  let fields ← Fields.object? ["format", "quantity", "candidate", "kind", "from", "to", "radius", "evidence"] value
  Fields.literal? "geolean-validation-discrepancy-warrant/1" (← Fields.field? fields "format")
  let declared : Warrant :=
    ⟨index, ← ref? fields "candidate", ← quantity? (← Fields.field? fields "quantity"),
      ← kind? (← Fields.field? fields "kind"), ← profile? bits (← Fields.field? fields "from"),
      ← profile? bits (← Fields.field? fields "to"), ← Fields.rational? bits (← Fields.field? fields "radius")⟩
  return ⟨declared, ← ref? fields "evidence"⟩

structure Originals where
  declaration : Document
  evidence : Document

structure ObservationCertificate (selected : SelectedObservation) (raw : Originals) (limits : Limits) (bits : ℕ) where
  declaration : Decoded (observation? bits selected.observation.source) raw.declaration limits
  identities : raw.declaration.Binds selected.observation.source ∧ raw.evidence.Binds selected.evidence ∧
    selected.observation.source.digest ≠ selected.evidence.digest
  scope_exact : declaration.val = selected

structure WarrantCertificate (selected : SelectedWarrant) (raw : Originals) (limits : Limits) (bits : ℕ) where
  declaration : Decoded (warrant? bits selected.warrant.source) raw.declaration limits
  identities : raw.declaration.Binds selected.warrant.source ∧ raw.evidence.Binds selected.evidence ∧
    selected.warrant.source.digest ≠ selected.evidence.digest
  scope_exact : declaration.val = selected

inductive Failure
  | originalMismatch
  | observationRejected
  | warrantRejected
  | scopeMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def decode {α : Type} (failure : Failure) (decoder : Value → Option α) (original : Document)
    (limits : Limits) : Except Failure (Decoded decoder original limits) :=
  match exact : Fields.decodeBytes decoder original.contents limits with
  | none => .error failure
  | some doc => .ok ⟨doc, exact⟩

def reopenObservation (selected : SelectedObservation) (raw : Originals) (limits : Limits) (bits : ℕ) :
    Except Failure (ObservationCertificate selected raw limits bits) := do
  let identities ← require (raw.declaration.Binds selected.observation.source ∧ raw.evidence.Binds selected.evidence ∧
    selected.observation.source.digest ≠ selected.evidence.digest) .originalMismatch
  let declaration ← decode .observationRejected (observation? bits selected.observation.source) raw.declaration limits
  let selectedScope ← require (declaration.val = selected) .scopeMismatch
  return ⟨declaration, identities.down, selectedScope.down⟩

def reopenWarrant (selected : SelectedWarrant) (raw : Originals) (limits : Limits) (bits : ℕ) :
    Except Failure (WarrantCertificate selected raw limits bits) := do
  let identities ← require (raw.declaration.Binds selected.warrant.source ∧ raw.evidence.Binds selected.evidence ∧
    selected.warrant.source.digest ≠ selected.evidence.digest) .originalMismatch
  let declaration ← decode .warrantRejected (warrant? bits selected.warrant.source) raw.declaration limits
  let selectedScope ← require (declaration.val = selected) .scopeMismatch
  return ⟨declaration, identities.down, selectedScope.down⟩

theorem ObservationCertificate.original_document {selected raw limits bits}
    (checked : ObservationCertificate selected raw limits bits) :
    OriginalDocument (observation? bits selected.observation.source) raw.declaration limits selected := by
  obtain ⟨value, original, admitted, projection⟩ := Fields.decodeBytes_sound checked.declaration.property
  exact ⟨value, original, admitted, projection.trans (congrArg some checked.scope_exact)⟩

theorem WarrantCertificate.original_document {selected raw limits bits}
    (checked : WarrantCertificate selected raw limits bits) :
    OriginalDocument (warrant? bits selected.warrant.source) raw.declaration limits selected := by
  obtain ⟨value, original, admitted, projection⟩ := Fields.decodeBytes_sound checked.declaration.property
  exact ⟨value, original, admitted, projection.trans (congrArg some checked.scope_exact)⟩

#print axioms ObservationCertificate.original_document
#print axioms WarrantCertificate.original_document

end GeoLean.Validation.DiscrepancyTransferDocument
