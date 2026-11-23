import GeoLean.Validation.CalibrationPredictionRequest

/-! Original scope and data are independent premises for empirical risk,
physical discrepancy, and paired covariance on the same selected law. -/
namespace GeoLean.Validation.CalibrationPredictionSource

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open GeoLean.Statistics.DependentRiskSource (Interpretation)
open SharedBiasOriginals (Document Decoded OriginalDocument)
open CalibrationPredictionOriginals (Study)
open CalibrationPredictionRequest (Request Report decodeRequest decodeReport)
open MeasureTheory
open scoped ProbabilityTheory

structure Originals where
  request : Document
  report : Document
  study : CalibrationPredictionStudy.Originals
  empirical : CalibrationPredictionEmpirical.Originals
  physical : CalibrationPredictionPhysical.Inputs
  covariance : CalibrationPredictionMomentSource.Originals

structure Pins where
  request : SourceIndex
  report : SourceIndex

def independentReferences (originals : Originals) (approved : Request) : List SourceIndex :=
  [approved.covariance.basis, approved.empirical.request, approved.empirical.report, approved.physical.request,
    approved.physical.report] ++
    originals.empirical.marginals.flatMap (fun original => [original.event.measured, original.warrant.measured]) ++
    originals.physical.approved.observations.flatMap (fun original => [original.observation.source, original.evidence]) ++
    DiscrepancyWarrants.channels.flatMap (fun channel =>
      match originals.physical.approved.warrants.atChannel channel with
      | none => []
      | some selected => [selected.original, selected.evidence])

def IndependentFromHeldOut (originals : Originals) (approved : Request)
    (trials : List (CalibrationPredictionStudy.OpenedTrial study limits)) : Prop :=
  let heldOut := trials.flatMap fun trial => [trial.selected.observation.digest, trial.observationDigest]
  ∀ original ∈ independentReferences originals approved, original.digest ∉ heldOut

instance (originals : Originals) (approved : Request)
    (trials : List (CalibrationPredictionStudy.OpenedTrial study limits)) :
    Decidable (IndependentFromHeldOut originals approved trials) := by
  unfold IndependentFromHeldOut
  infer_instance

structure Certificate (originals : Originals) (pins : Pins) (approved : Request) (study : Study)
    (limits : Limits) (bits : ℕ) where
  request : Decoded (decodeRequest bits) originals.request limits
  report : Decoded (decodeReport bits) originals.report limits
  exact_originals : originals.request.Binds pins.request ∧ originals.report.Binds pins.report
  exact_selection : request.val = approved
  report_ref : report.val.request = pins.request
  valid : approved.Valid
  registered : CalibrationPredictionStudy.Certificate originals.study approved.study study limits
  empirical : CalibrationPredictionEmpirical.Certificate approved.empirical study originals.empirical limits
  physical : CalibrationPredictionPhysical.Certificate approved.physical study approved.budget originals.physical
  covariance : CalibrationPredictionMomentSource.Certificate approved.covariance study approved.study originals.covariance limits bits
  independent : IndependentFromHeldOut originals approved registered.trials.val
  exact_report : report.val.result =
    approved.projection empirical.risk.packet.report.successLower covariance.report.val.contrastVariance

inductive Failure
  | originalMismatch
  | requestRejected
  | reportRejected
  | selectionMismatch
  | reportReferenceMismatch
  | invalidRequirements
  | studyRejected (reason : CalibrationPredictionStudy.Failure)
  | empiricalRejected (reason : CalibrationPredictionEmpirical.Failure)
  | physicalRejected (reason : CalibrationPredictionPhysical.Failure)
  | covarianceRejected (reason : CalibrationPredictionMomentSource.Failure)
  | heldOutLeakage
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

def replay (originals : Originals) (pins : Pins) (approved : Request) (study : Study)
    (limits : Limits) (bits : ℕ) : Except Failure (Certificate originals pins approved study limits bits) := do
  let identities ← require (originals.request.Binds pins.request ∧ originals.report.Binds pins.report) .originalMismatch
  let request ← decode .requestRejected (decodeRequest bits) originals.request limits
  let report ← decode .reportRejected (decodeReport bits) originals.report limits
  let desired ← require (request.val = approved) .selectionMismatch
  let reference ← require (report.val.request = pins.request) .reportReferenceMismatch
  let valid ← require approved.Valid .invalidRequirements
  let registered ← (CalibrationPredictionStudy.replay originals.study approved.study study limits).mapError .studyRejected
  let independent ← require (IndependentFromHeldOut originals approved registered.trials.val) .heldOutLeakage
  let empirical ← (CalibrationPredictionEmpirical.replay approved.empirical study originals.empirical limits).mapError .empiricalRejected
  let physical ← (CalibrationPredictionPhysical.replay approved.physical study approved.budget originals.physical).mapError .physicalRejected
  let covariance ← (CalibrationPredictionMomentSource.replay approved.covariance study approved.study
    originals.covariance limits bits).mapError .covarianceRejected
  let summary ← require (report.val.result =
    approved.projection empirical.risk.packet.report.successLower covariance.report.val.contrastVariance) .reportProjectionMismatch
  return ⟨request, report, identities.down, desired.down, reference.down, valid.down, registered, empirical,
    physical, covariance, independent.down, summary.down⟩

theorem Certificate.original_documents {originals pins approved study limits bits}
    (checked : Certificate originals pins approved study limits bits) :
    OriginalDocument (decodeRequest bits) originals.request limits approved ∧
      OriginalDocument (decodeReport bits) originals.report limits checked.report.val :=
  ⟨checked.exact_selection ▸ Fields.decodeBytes_sound checked.request.property,
    Fields.decodeBytes_sound checked.report.property⟩

def Certificate.application {originals pins approved study limits bits} {Ω : Type*} [MeasurableSpace Ω]
    (checked : Certificate originals pins approved study limits bits)
    (interpretation : Interpretation (Ω := Ω) checked.empirical.risk.selected)
    (empirical : CalibratedPredictionRisk.EmpiricalApplication interpretation approved.empirical.roles approved.budget)
    (physical : Ω → DiscrepancyApplication.Application)
    (exactCorrection : ∀ sample, empirical.physicalCorrection sample = (physical sample).discrepancy approved.physical.target)
    (warrants : ∀ sample channel original, originals.physical.approved.bundle.atChannel channel = some original →
      (physical sample).Confirms channel original) :
    CalibratedPredictionRisk.Application interpretation approved.empirical.roles approved.budget :=
  ⟨empirical, checked.physical.physical_premise physical empirical.physicalCorrection exactCorrection warrants⟩

theorem Certificate.conditional_coverage {originals pins approved study limits bits} {Ω : Type*} [MeasurableSpace Ω]
    (checked : Certificate originals pins approved study limits bits)
    (interpretation : Interpretation (Ω := Ω) checked.empirical.risk.selected)
    (empirical : CalibratedPredictionRisk.EmpiricalApplication interpretation approved.empirical.roles approved.budget)
    (physical : Ω → DiscrepancyApplication.Application)
    (exactCorrection : ∀ sample, empirical.physicalCorrection sample = (physical sample).discrepancy approved.physical.target)
    (warrants : ∀ sample channel original, originals.physical.approved.bundle.atChannel channel = some original →
      (physical sample).Confirms channel original) :
    (checked.report.val.result.coverage : ℝ) ≤
      interpretation.law.real (checked.application interpretation empirical physical exactCorrection warrants).success := by
  rw [checked.exact_report]
  exact checked.empirical.scoped_coverage interpretation _

theorem Certificate.conditional_variance {originals pins approved study limits bits} {Ω : Type*} [MeasurableSpace Ω]
    (checked : Certificate originals pins approved study limits bits)
    (interpretation : Interpretation (Ω := Ω) checked.empirical.risk.selected)
    (empirical : CalibratedPredictionRisk.EmpiricalApplication interpretation approved.empirical.roles approved.budget)
    (moments : CalibrationPredictionMoments.Meaning checked.covariance.basis.val.moments empirical.errors interpretation.law) :
    Var[empirical.errors.contrast; interpretation.law] = (checked.report.val.result.contrastVariance : ℝ) := by
  letI := interpretation.probability
  rw [checked.exact_report]
  exact checked.covariance.contrast_variance moments

theorem Certificate.report_requirements {originals pins approved study limits bits}
    (checked : Certificate originals pins approved study limits bits)
    (status : checked.report.val.result.status = .withinRequirements) :
    checked.report.val.result.upper ≤ approved.maximumError ∧ approved.minimumCoverage ≤ checked.report.val.result.coverage := by
  rw [checked.exact_report] at status ⊢
  exact (approved.requirements_iff _ _).mp status

#print axioms Certificate.original_documents
#print axioms Certificate.conditional_coverage
#print axioms Certificate.conditional_variance
#print axioms Certificate.report_requirements

end GeoLean.Validation.CalibrationPredictionSource
