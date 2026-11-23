import GeoLean.Statistics.FrontierClaim
import GeoLean.Statistics.InferenceTargetSource

/-! Original inferential references retain the complete target and diagnostic scope. -/
namespace GeoLean.Statistics.FrontierInference

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open InferenceTarget InferenceTargetSource
open FrontierClaim (NativeScope MethodOriginals Route)

inductive Finding (Profile : Type) (meaning : Profile → Request → Prop)
    {requestBytes : List UInt8} {limits : Limits} (request : RequestCertificate requestBytes limits)
    (reportBytes : List UInt8) where
  | analytical
      {decode : Value → Option (ResultPacket Profile)} {corresponds : Profile → Request → Prop}
      (original : ResultCertificate decode corresponds request reportBytes)
      (native : meaning original.packet.profile request.selected)
  | diagnostic (original : DiagnosticCertificate request reportBytes)

def Finding.route (finding : Finding Profile meaning request reportBytes) : Route :=
  match finding with
  | .analytical .. => .inference
  | .diagnostic _ => .diagnostic

def Finding.diagnosticScope (finding : Finding Profile meaning request reportBytes) :
    Option (DiagnosticPurpose × SourceIndex) :=
  match finding with
  | .analytical .. => none
  | .diagnostic original => some (original.diagnostic.purpose, original.diagnostic.evaluationScope)

def Finding.nativeScope {requestBytes reportBytes : List UInt8} {limits : Limits}
    {request : RequestCertificate requestBytes limits} (finding : Finding Profile meaning request reportBytes)
    (method : MethodOriginals) (outputMeaning : SourceIndex) : NativeScope :=
  ⟨⟨finding.route, request.selected.candidate, request.selected.estimand, outputMeaning⟩,
    {method with method := request.selected.method}, requestBytes, reportBytes⟩

structure SameInference (primary reference : Request) : Prop where
  same_target : primary.target = reference.target
  same_type : primary.outputType = reference.outputType

variable {P R : Type} {primaryMeaning : P → Request → Prop} {referenceMeaning : R → Request → Prop}
  {primaryRequestBytes primaryReportBytes referenceRequestBytes referenceReportBytes : List UInt8} {limits : Limits}
  {primaryRequest : RequestCertificate primaryRequestBytes limits}
  {referenceRequest : RequestCertificate referenceRequestBytes limits}

structure Pair (review : FrontierClaim.Review)
    (primary : Finding P primaryMeaning primaryRequest primaryReportBytes)
    (reference : Finding R referenceMeaning referenceRequest referenceReportBytes)
    (primaryOriginals referenceOriginals : MethodOriginals) (outputMeaning : SourceIndex) : Prop where
  source : FrontierClaim.Bound review
    (primary.nativeScope primaryOriginals outputMeaning) (reference.nativeScope referenceOriginals outputMeaning)
  same_target : SameInference primaryRequest.selected referenceRequest.selected
  same_diagnostic_scope : primary.diagnosticScope = reference.diagnosticScope

inductive Failure where
  | source (failure : FrontierClaim.Failure)
  | changedConditioningOrTarget
  | changedOutputType
  | changedDiagnosticScope
  deriving DecidableEq, Repr

def bind (certificate : FrontierClaim.Certificate original limits)
    (primary : Finding P primaryMeaning primaryRequest primaryReportBytes)
    (reference : Finding R referenceMeaning referenceRequest referenceReportBytes)
    (primaryOriginals referenceOriginals : MethodOriginals) (outputMeaning : SourceIndex) :
    Except Failure {checked : FrontierClaim.Certificate original limits //
      Pair checked.review primary reference primaryOriginals referenceOriginals outputMeaning} := do
  let bound ← (certificate.bind (primary.nativeScope primaryOriginals outputMeaning)
    (reference.nativeScope referenceOriginals outputMeaning)).mapError .source
  if target : primaryRequest.selected.target = referenceRequest.selected.target then
    if output : primaryRequest.selected.outputType = referenceRequest.selected.outputType then
      if diagnostic : primary.diagnosticScope = reference.diagnosticScope then
        return ⟨bound.val, bound.property, ⟨target, output⟩, diagnostic⟩
      else .error .changedDiagnosticScope
    else .error .changedOutputType
  else .error .changedConditioningOrTarget

theorem Finding.inference_requires_native_warrant
    (finding : Finding Profile meaning request reportBytes)
    (target : finding.route = .inference) : ∃ profile : Profile, meaning profile request.selected := by
  cases finding with
  | analytical original proof => exact ⟨original.packet.profile, proof⟩
  | diagnostic _ => cases target

theorem Pair.preserves_original_subject {review : FrontierClaim.Review}
    {primary : Finding P primaryMeaning primaryRequest primaryReportBytes}
    {reference : Finding R referenceMeaning referenceRequest referenceReportBytes}
    {primaryOriginals referenceOriginals : MethodOriginals} {outputMeaning : SourceIndex}
    (bound : Pair review primary reference primaryOriginals referenceOriginals outputMeaning) :
    primaryRequest.selected.candidate = referenceRequest.selected.candidate ∧
      primaryRequest.selected.estimand = referenceRequest.selected.estimand ∧
      primaryRequest.selected.target = referenceRequest.selected.target ∧
      primaryRequest.selected.outputType = referenceRequest.selected.outputType := by
  have scope := bound.source.primary_scope.trans bound.source.reference_scope.symm
  exact ⟨congrArg FrontierClaim.Scope.candidate scope, congrArg FrontierClaim.Scope.target scope,
    bound.same_target.same_target, bound.same_target.same_type⟩

theorem Pair.diagnostic_authority {original : List UInt8} (certificate : FrontierClaim.Certificate original limits)
    {primary : Finding P primaryMeaning primaryRequest primaryReportBytes}
    {reference : Finding R referenceMeaning referenceRequest referenceReportBytes}
    {primaryOriginals referenceOriginals : MethodOriginals} {outputMeaning : SourceIndex}
    (bound : Pair certificate.review primary reference primaryOriginals referenceOriginals outputMeaning)
    (diagnostic : primary.route = .diagnostic) : certificate.review.authority = .descriptive :=
  certificate.observational_output_is_descriptive (Or.inl
    ((congrArg FrontierClaim.Scope.route bound.source.primary_scope).symm.trans diagnostic))

#print axioms Finding.inference_requires_native_warrant
#print axioms Pair.preserves_original_subject
#print axioms Pair.diagnostic_authority

end GeoLean.Statistics.FrontierInference
