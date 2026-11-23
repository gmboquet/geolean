import GeoLean.UQ.CoupledModeApproximationBatch
import GeoLean.Statistics.StatisticalProgramReplay

/-! Reopen and bind the original fitted chronology and numerical order companion.
The verifier authenticates the independently measured file and warrant identities. -/
namespace GeoLean.UQ.CoupledModeApproximationSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Statistics.AffineMeasurementOriginals (label?)
open GeoLean.UQ.CoupledModeApproximation (Estimate Approximation Projection Status MassPair)
open GeoLean.UQ.CoupledModeApproximationBatch (Key Entry)
open GeoLean.UQ.CoupledModeApproximationBridge (OrderClaim)
open GeoLean.Wire
open CalibratedPosteriorBounds (Direction)
open CoupledChronologyOriginals (Registration)
open CoupledHistoryOriginals (World)
open CoupledChronologyMixture (Rows rowsOK)
open CoupledChronologyPosteriorLaw (Family OrderTables orderChecks)
open CoupledChronologyComponentMeasure (lowerChecks)
open AffinePolygonMoments (Band)

structure Selection where
  candidate : SourceIndex
  chronology : SourceIndex
  model : SourceIndex
  estimates : SourceIndex
  target : String
  deriving DecidableEq

structure Measurement where
  key : Key
  warrant : SourceIndex
  approximation : Approximation

structure Result where
  key : Key
  projection : Projection

structure Report where
  selected : Selection
  results : List Result

private abbrev Obj := List (String × Value)

private def reference? (fields : Obj) (name : String) : Option SourceIndex :=
  Fields.field? fields name >>= decodeSourceReference

private def rational? (bits : ℕ) (fields : Obj) (name : String) : Option ℚ :=
  Fields.field? fields name >>= Fields.rational? bits

def decodeSelection (value : Value) : Option Selection := do
  let fields ← Fields.object? ["format", "candidate", "chronology", "model", "estimates", "target"] value
  Fields.literal? "geolean-coupled-posterior-mode-order-approximation/1" (← Fields.field? fields "format")
  return ⟨← reference? fields "candidate", ← reference? fields "chronology", ← reference? fields "model",
    ← reference? fields "estimates", ← label? (← Fields.field? fields "target")⟩

private def direction? : Value → Option Direction
  | .string "before" => some .before
  | .string "after" => some .after
  | .string "tie" => some .tie
  | _ => none

private def key? (fields : Obj) : Option Key := do
  return ⟨← label? (← Fields.field? fields "prior"),
    ← label? (← Fields.field? fields "mode"), ← direction? (← Fields.field? fields "order")⟩

private def estimate? (bits : ℕ) (value : Value) : Option Estimate := do
  let fields ← Fields.object? ["value", "radius"] value
  return ⟨← rational? bits fields "value", ← rational? bits fields "radius"⟩

private def measurement? (bits : ℕ) (value : Value) : Option Measurement := do
  let fields ← Fields.object? ["prior", "mode", "order", "warrant", "event", "other"] value
  return ⟨← key? fields, ← reference? fields "warrant",
    ⟨← estimate? bits (← Fields.field? fields "event"), ← estimate? bits (← Fields.field? fields "other")⟩⟩

def decodeEstimates (bits : ℕ) (value : Value) : Option (List Measurement) := do
  let fields ← Fields.object? ["format", "entries"] value
  Fields.literal? "geolean-coupled-posterior-mode-order-estimates/1" (← Fields.field? fields "format")
  Fields.array? (measurement? bits) (← Fields.field? fields "entries")

private def band? (bits : ℕ) (value : Value) : Option Band := do
  let fields ← Fields.object? ["lower", "upper"] value
  let lower ← rational? bits fields "lower"
  let upper ← rational? bits fields "upper"
  guard (0 ≤ lower ∧ lower ≤ upper)
  return (lower, upper)

private def status? (bits : ℕ) (tag probability : Value) : Option Status :=
  match tag, probability with
  | .string "ZERO_EVIDENCE", .null => some .zeroEvidence
  | .string "NORMALIZER_UNRESOLVED", .null => some .normalizerUnresolved
  | .string "CONDITIONAL", value => do
    let band ← band? bits value
    guard (band.2 ≤ 1)
    return .conditional band
  | _, _ => none

private def result? (bits : ℕ) (value : Value) : Option Result := do
  let fields ← Fields.object? ["prior", "mode", "order", "event", "other", "status", "probability"] value
  let event ← band? bits (← Fields.field? fields "event")
  let other ← band? bits (← Fields.field? fields "other")
  let status ← status? bits (← Fields.field? fields "status") (← Fields.field? fields "probability")
  return ⟨← key? fields, ⟨⟨event, other⟩, status⟩⟩

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "selected", "results"] value
  Fields.literal? "geolean-coupled-posterior-mode-order-result/1" (← Fields.field? fields "format")
  return ⟨← decodeSelection (← Fields.field? fields "selected"),
    ← Fields.array? (result? bits) (← Fields.field? fields "results")⟩

structure Originals where
  request : List UInt8
  chronology : List UInt8
  model : List UInt8
  estimates : List UInt8
  report : List UInt8

structure Pins where
  candidate : SourceIndex
  request : SourceIndex
  chronology : SourceIndex
  model : SourceIndex
  estimates : SourceIndex
  report : SourceIndex
  target : String
  warrants : List (Key × SourceIndex)

def Pins.Binds (pins : Pins) (originals : Originals) (selected : Selection) : Prop :=
  selected.candidate = pins.candidate ∧ selected.chronology = pins.chronology ∧ selected.model = pins.model ∧
    selected.estimates = pins.estimates ∧ selected.target = pins.target ∧
    [pins.candidate.digest, pins.request.digest, pins.chronology.digest, pins.model.digest, pins.estimates.digest,
      pins.report.digest].Nodup ∧
    pins.request.bytes = originals.request.length ∧ pins.chronology.bytes = originals.chronology.length ∧
    pins.model.bytes = originals.model.length ∧ pins.estimates.bytes = originals.estimates.length ∧
    pins.report.bytes = originals.report.length

instance (pins : Pins) (originals : Originals) (selected : Selection) : Decidable (pins.Binds originals selected) := by
  unfold Pins.Binds
  infer_instance

private def combine : List Measurement → List Result → Option (List Entry)
  | [], [] => some []
  | measurement :: rest, result :: other => do
    guard (measurement.key = result.key)
    let tail ← combine rest other
    return ⟨measurement.key, measurement.warrant, measurement.approximation, result.projection⟩ :: tail
  | _, _ => none

inductive Failure where
  | requestRejected
  | chronologyRejected
  | modelRejected
  | estimatesRejected
  | reportRejected
  | originalMismatch
  | selectionMismatch
  | registrationMismatch
  | rowCorrespondenceMismatch
  | warrantMismatch
  | predecessorRejected
  | rowProjectionMismatch
  deriving DecidableEq, Repr

private abbrev Decoded {α : Type} (decode : Value → Option α) (bytes : List UInt8) (limits : Limits) :=
  {document : α // Fields.decodeBytes decode bytes limits = some document}

private def requireDecode {α : Type} (failure : Failure) (decode : Value → Option α)
    (bytes : List UInt8) (limits : Limits) : Except Failure (Decoded decode bytes limits) :=
  match exact : Fields.decodeBytes decode bytes limits with
  | none => .error failure
  | some document => .ok ⟨document, exact⟩

structure Documents (originals : Originals) (limits : Limits) (bits : ℕ) where
  request : Decoded decodeSelection originals.request limits
  chronology : Decoded some originals.chronology limits
  model : Decoded some originals.model limits
  estimates : Decoded (decodeEstimates bits) originals.estimates limits
  report : Decoded (decodeReport bits) originals.report limits

structure Certificate {n : ℕ} (originals : Originals) (pins : Pins) (limits : Limits) (bits : ℕ)
    (lookup : String → String → Option (World n)) (rows : Rows) (tables : OrderTables) where
  documents : Documents originals limits bits
  approved : pins.Binds originals documents.request.val
  selection_exact : documents.report.val.selected = documents.request.val
  registration : Registration
  original_registration :
    CoupledChronologyOriginals.registration documents.chronology.val documents.model.val
      pins.model.digest pins.target = some registration
  entries : List Entry
  original_rows : combine documents.estimates.val documents.report.val.results = some entries
  approved_warrants : entries.map (fun row => (row.key, row.warrant)) = pins.warrants
  dimension : n = 1 ∨ n = 2
  original_mass : rowsOK registration lookup rows = true
  original_lower_bounds : lowerChecks rows = true
  table_roster : tables.map Prod.fst = registration.roster.map Prod.fst
  original_order : orderChecks registration lookup rows tables = true
  checked_projection : CoupledModeApproximationBatch.Certificate registration rows tables entries

def replay {n : ℕ} (originals : Originals) (pins : Pins) (limits : Limits) (bits : ℕ)
    (lookup : String → String → Option (World n)) (rows : Rows) (tables : OrderTables) :
    Except Failure (Certificate originals pins limits bits lookup rows tables) := do
  let request ← requireDecode .requestRejected decodeSelection originals.request limits
  if approved : pins.Binds originals request.val then
    let chronology ← requireDecode .chronologyRejected some originals.chronology limits
    let model ← requireDecode .modelRejected some originals.model limits
    let estimates ← requireDecode .estimatesRejected (decodeEstimates bits) originals.estimates limits
    let report ← requireDecode .reportRejected (decodeReport bits) originals.report limits
    let documents : Documents originals limits bits := ⟨request, chronology, model, estimates, report⟩
    if selectionExact : report.val.selected = request.val then
      match registered : CoupledChronologyOriginals.registration chronology.val model.val pins.model.digest pins.target with
      | none => .error .registrationMismatch
      | some registration =>
        match assembled : combine estimates.val report.val.results with
        | none => .error .rowCorrespondenceMismatch
        | some entries =>
          if warrants : entries.map (fun row => (row.key, row.warrant)) = pins.warrants then
            if supported : (n = 1 ∨ n = 2) ∧ rowsOK registration lookup rows = true ∧
                lowerChecks rows = true ∧ tables.map Prod.fst = registration.roster.map Prod.fst ∧
                orderChecks registration lookup rows tables = true then
              if projected : CoupledModeApproximationBatch.check registration rows tables entries = true then
                .ok ⟨documents, approved, selectionExact, registration, registered, entries, assembled, warrants,
                  supported.1, supported.2.1, supported.2.2.1, supported.2.2.2.1, supported.2.2.2.2,
                  CoupledModeApproximationBatch.checked_certificate projected⟩
              else .error .rowProjectionMismatch
            else .error .predecessorRejected
          else .error .warrantMismatch
    else .error .selectionMismatch
  else .error .originalMismatch

def OriginalDocument {α : Type} (decode : Value → Option α) (bytes : List UInt8) (limits : Limits)
    (document : α) : Prop :=
  ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧ decode value = some document

variable {n : ℕ} {originals : Originals} {pins : Pins} {limits : Limits} {bits : ℕ}
    {lookup : String → String → Option (World n)} {rows : Rows} {tables : OrderTables}

theorem Certificate.original_documents (checked : Certificate originals pins limits bits lookup rows tables) :
    OriginalDocument decodeSelection originals.request limits checked.documents.request.val ∧
      OriginalDocument some originals.chronology limits checked.documents.chronology.val ∧
      OriginalDocument some originals.model limits checked.documents.model.val ∧
      OriginalDocument (decodeEstimates bits) originals.estimates limits checked.documents.estimates.val ∧
      OriginalDocument (decodeReport bits) originals.report limits checked.documents.report.val :=
  ⟨Fields.decodeBytes_sound checked.documents.request.property, Fields.decodeBytes_sound checked.documents.chronology.property,
    Fields.decodeBytes_sound checked.documents.model.property, Fields.decodeBytes_sound checked.documents.estimates.property,
    Fields.decodeBytes_sound checked.documents.report.property⟩

theorem Certificate.conditional_order (checked : Certificate originals pins limits bits lookup rows tables)
    (family : Family checked.registration lookup rows) (entry : Entry) (retained : entry ∈ checked.entries)
    (warranted : ∀ prior, checked.registration.priors.lookup entry.key.prior = some prior → entry.Warranted family prior) :
    ∃ prior, checked.registration.priors.lookup entry.key.prior = some prior ∧
      OrderClaim family prior entry.key.mode entry.key.direction entry.projection :=
  checked.checked_projection.original_order_rows checked.dimension checked.original_mass checked.original_lower_bounds
    checked.original_order family entry retained warranted

#print axioms Certificate.original_documents
#print axioms Certificate.conditional_order

end GeoLean.UQ.CoupledModeApproximationSource
