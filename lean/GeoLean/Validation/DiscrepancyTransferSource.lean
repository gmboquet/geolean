import GeoLean.Validation.DiscrepancyTransferRequest

/-! Original conditional validation transfer. Measured scope, original
operator identities and the independent warrant evidence are retained.
The report describes only the selected mathematical conclusion. -/
namespace GeoLean.Validation.DiscrepancyTransferSource

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document OriginalDocument Decoded)
open DiscrepancyWarrants (Kind Channel)
open DiscrepancyTransferDocument (ObservationCertificate WarrantCertificate SelectedObservation SelectedWarrant)
open DiscrepancyTransferRequest (Request Report decodeRequest decodeReport)
open DiscrepancyApplication (Application)

abbrev EvidenceDocuments := DiscrepancyTransferDocument.Originals

structure Context where
  candidate : Document
  quantity : Document
  unit : Document
  spatialFrame : Document
  timeFrame : Document
  operators : List Document

def requestedOperators (request : Request) : List SourceIndex :=
  (request.anchor.scale.operator :: request.target.scale.operator ::
    request.observations.map (fun observed => observed.observation.scope.scale.operator)).eraseDups

def Context.Binds (context : Context) (request : Request) : Prop :=
  context.candidate.Binds request.candidate ∧ context.quantity.Binds request.quantity.original ∧
    context.unit.Binds request.quantity.unit ∧ context.spatialFrame.Binds request.quantity.spatialFrame ∧
    context.timeFrame.Binds request.quantity.timeFrame ∧
    context.operators.map Document.measured = requestedOperators request ∧
    (∀ original ∈ context.operators, original.Binds original.measured)

instance (context : Context) (request : Request) : Decidable (context.Binds request) := by
  unfold Context.Binds
  infer_instance

structure WarrantOriginals where
  anchor : EvidenceDocuments
  location : Option EvidenceDocuments
  scale : Option EvidenceDocuments
  regime : Option EvidenceDocuments

structure Originals where
  request : Document
  report : Document
  context : Context
  observations : List EvidenceDocuments
  warrants : WarrantOriginals

structure Pins where
  request : SourceIndex
  report : SourceIndex

structure OpenedObservation (limits : Limits) (bits : ℕ) where
  selected : SelectedObservation
  originals : EvidenceDocuments
  checked : ObservationCertificate selected originals limits bits

private abbrev OpenedObservations (selected : List SelectedObservation) (limits : Limits) (bits : ℕ) :=
  {rows : List (OpenedObservation limits bits) // rows.map OpenedObservation.selected = selected}

inductive OpenedTransition (limits : Limits) (bits : ℕ) : Option SelectedWarrant → Option EvidenceDocuments → Type
  | unchanged : OpenedTransition limits bits none none
  | changed {selected originals} (checked : WarrantCertificate selected originals limits bits) :
      OpenedTransition limits bits (some selected) (some originals)

structure CheckedWarrants (request : Request) (originals : WarrantOriginals) (limits : Limits) (bits : ℕ) where
  anchor : WarrantCertificate (request.selected .anchor .validatedAnchor request.warrants.anchor) originals.anchor limits bits
  location : OpenedTransition limits bits (request.selectedTransition .location) originals.location
  scale : OpenedTransition limits bits (request.selectedTransition .scale) originals.scale
  regime : OpenedTransition limits bits (request.selectedTransition .regime) originals.regime

structure Certificate (originals : Originals) (pins : Pins) (approved : Request) (limits : Limits) (bits : ℕ) where
  request : Decoded (decodeRequest bits) originals.request limits
  report : Decoded (decodeReport bits) originals.report limits
  requested_originals : originals.request.Binds pins.request ∧ originals.report.Binds pins.report
  exact_request : request.val = approved
  report_request : report.val.request = pins.request
  context : originals.context.Binds approved
  tolerance : 0 ≤ approved.tolerance
  exact_roles : approved.RolesExact
  mathematical : DiscrepancyWarrants.Certificate approved.plan approved.candidate approved.budget approved.bundle
  observations : OpenedObservations approved.observations limits bits
  warrants : CheckedWarrants approved originals.warrants limits bits
  exact_report : report.val.result = approved.projection

inductive Failure
  | originalMismatch
  | requestRejected
  | reportRejected
  | selectionMismatch
  | requestReferenceMismatch
  | contextMismatch
  | invalidTolerance
  | warrantsSelectionMismatch
  | scopeRejected (reason : DiscrepancyWarrants.Failure)
  | observationCountMismatch
  | observationRejected (reason : DiscrepancyTransferDocument.Failure)
  | warrantRosterMismatch (channel : Channel)
  | warrantRejected (channel : Channel) (reason : DiscrepancyTransferDocument.Failure)
  | reportProjectionMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def decode {α : Type} (failure : Failure) (decoder : Value → Option α) (original : Document)
    (limits : Limits) : Except Failure (Decoded decoder original limits) :=
  match exact : Fields.decodeBytes decoder original.contents limits with
  | none => .error failure
  | some doc => .ok ⟨doc, exact⟩

private def reopenObservations (limits : Limits) (bits : ℕ) :
    (selected : List SelectedObservation) → List EvidenceDocuments → Except Failure (OpenedObservations selected limits bits)
  | [], [] => pure ⟨[], rfl⟩
  | first :: rest, original :: next => do
    let opened ← (DiscrepancyTransferDocument.reopenObservation first original limits bits).mapError .observationRejected
    let tail ← reopenObservations limits bits rest next
    return ⟨⟨first, original, opened⟩ :: tail.val, by simp [tail.property]⟩
  | _, _ => throw .observationCountMismatch

private def reopenTransition (limits : Limits) (bits : ℕ) (channel : Channel) :
    (selected : Option SelectedWarrant) → (originals : Option EvidenceDocuments) →
      Except Failure (OpenedTransition limits bits selected originals)
  | none, none => pure .unchanged
  | some selected, some originals => do
    let checked ← (DiscrepancyTransferDocument.reopenWarrant selected originals limits bits).mapError
      (Failure.warrantRejected channel)
    return .changed checked
  | _, _ => throw (.warrantRosterMismatch channel)

private def reopenWarrants (request : Request) (originals : WarrantOriginals) (limits : Limits) (bits : ℕ) :
    Except Failure (CheckedWarrants request originals limits bits) := do
  let anchor ← (DiscrepancyTransferDocument.reopenWarrant (request.selected .anchor .validatedAnchor request.warrants.anchor)
    originals.anchor limits bits).mapError (Failure.warrantRejected .anchor)
  let location ← reopenTransition limits bits .location (request.selectedTransition .location) originals.location
  let scale ← reopenTransition limits bits .scale (request.selectedTransition .scale) originals.scale
  let regime ← reopenTransition limits bits .regime (request.selectedTransition .regime) originals.regime
  return ⟨anchor, location, scale, regime⟩

def replay (originals : Originals) (pins : Pins) (approved : Request) (limits : Limits) (bits : ℕ) :
    Except Failure (Certificate originals pins approved limits bits) := do
  let identities ← require (originals.request.Binds pins.request ∧ originals.report.Binds pins.report) .originalMismatch
  let request ← decode .requestRejected (decodeRequest bits) originals.request limits
  let report ← decode .reportRejected (decodeReport bits) originals.report limits
  let exact ← require (request.val = approved) .selectionMismatch
  let reportRef ← require (report.val.request = pins.request) .requestReferenceMismatch
  let context ← require (originals.context.Binds approved) .contextMismatch
  let tolerance ← require (0 ≤ approved.tolerance) .invalidTolerance
  let roles ← require approved.RolesExact .warrantsSelectionMismatch
  let mathematical ← (DiscrepancyWarrants.check approved.plan approved.candidate approved.budget approved.bundle).mapError
    .scopeRejected
  let observations ← reopenObservations limits bits approved.observations originals.observations
  let warrants ← reopenWarrants approved originals.warrants limits bits
  let projection ← require (report.val.result = approved.projection) .reportProjectionMismatch
  return ⟨request, report, identities.down, exact.down, reportRef.down, context.down, tolerance.down, roles.down,
    mathematical, observations, warrants, projection.down⟩

theorem Certificate.original_documents {originals pins approved limits bits}
    (checked : Certificate originals pins approved limits bits) :
    OriginalDocument (decodeRequest bits) originals.request limits approved ∧
      OriginalDocument (decodeReport bits) originals.report limits checked.report.val :=
  ⟨checked.exact_request ▸ Fields.decodeBytes_sound checked.request.property,
    Fields.decodeBytes_sound checked.report.property⟩

theorem Certificate.conditional_target_bound {originals pins approved limits bits}
    (checked : Certificate originals pins approved limits bits) (application : Application)
    (premises : ∀ channel original, approved.bundle.atChannel channel = some original → application.Confirms channel original) :
    |application.discrepancy approved.target| ≤ (checked.report.val.result.upper : ℝ) := by
  rw [checked.exact_report]
  exact DiscrepancyApplication.exact_target_discrepancy checked.mathematical application premises

theorem Certificate.conditional_within_limit {originals pins approved limits bits}
    (checked : Certificate originals pins approved limits bits) (application : Application)
    (premises : ∀ channel original, approved.bundle.atChannel channel = some original → application.Confirms channel original)
    (within : checked.report.val.result.status = .withinLimit) :
    |application.discrepancy approved.target| ≤ (approved.tolerance : ℝ) := by
  rw [checked.exact_report] at within
  have withinLimit := approved.within_limit_iff.mp within
  have bound := checked.conditional_target_bound application premises
  rw [checked.exact_report] at bound
  exact bound.trans (by change (approved.budget.total : ℝ) ≤ (approved.tolerance : ℝ); exact_mod_cast withinLimit)

#print axioms Certificate.original_documents
#print axioms Certificate.conditional_target_bound
#print axioms Certificate.conditional_within_limit

end GeoLean.Validation.DiscrepancyTransferSource
