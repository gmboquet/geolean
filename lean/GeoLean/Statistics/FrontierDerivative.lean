import GeoLean.Statistics.FrontierClaim
import GeoLean.Dynamics.DerivativeMeaning

/-! Separate derivative and forward errors on the same original comparison. -/
namespace GeoLean.Statistics.FrontierDerivative

open GeoLean.General (SourceIndex)
open GeoLean.Dynamics.DerivativeMeaning
open GeoLean.Wire (Limits)
open FrontierClaim (NativeScope MethodOriginals)

def nativeScope {requestBytes reportBytes : List UInt8} {limits : Limits}
    (checked : Certificate requestBytes reportBytes limits) (candidate : SourceIndex)
    (originals : MethodOriginals) : NativeScope :=
  let selected := checked.request.declaration
  ⟨⟨.derivative, candidate, selected.differentiationVariable, selected.normalization⟩,
    originals, requestBytes, reportBytes⟩

variable {primaryRequest primaryReport referenceRequest referenceReport : List UInt8} {limits : Limits}

structure Pair (review : FrontierClaim.Review)
    (primary : Certificate primaryRequest primaryReport limits)
    (reference : Certificate referenceRequest referenceReport limits)
    (primaryCandidate referenceCandidate : SourceIndex) (primaryOriginals referenceOriginals : MethodOriginals) :
    Prop where
  source : FrontierClaim.Bound review
    (nativeScope primary primaryCandidate primaryOriginals) (nativeScope reference referenceCandidate referenceOriginals)
  same_declaration : primary.request.declaration = reference.request.declaration

inductive Failure where
  | source (failure : FrontierClaim.Failure)
  | changedDerivativeDeclaration
  deriving DecidableEq, Repr

def bind (certificate : FrontierClaim.Certificate original limits)
    (primary : Certificate primaryRequest primaryReport limits)
    (reference : Certificate referenceRequest referenceReport limits)
    (primaryCandidate referenceCandidate : SourceIndex) (primaryOriginals referenceOriginals : MethodOriginals) :
    Except Failure {checked : FrontierClaim.Certificate original limits //
      Pair checked.review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals} := do
  let bound ← (certificate.bind (nativeScope primary primaryCandidate primaryOriginals)
    (nativeScope reference referenceCandidate referenceOriginals)).mapError .source
  if same : primary.request.declaration = reference.request.declaration then
    return ⟨bound.val, bound.property, same⟩
  else .error .changedDerivativeDeclaration

variable {review : FrontierClaim.Review}
  {primary : Certificate primaryRequest primaryReport limits}
  {reference : Certificate referenceRequest referenceReport limits}
  {primaryCandidate referenceCandidate : SourceIndex} {primaryOriginals referenceOriginals : MethodOriginals}

theorem Pair.exact_reference_report
    (bound : Pair review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals) :
    primary.packet.report = reference.packet.report :=
  primary.exact_report.trans ((congrArg Declaration.report bound.same_declaration).trans reference.exact_report.symm)

theorem Pair.separate_error_inequalities
    (bound : Pair review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals)
    {point : ℝ} (inDomain : point ∈ Set.Icc (primary.request.declaration.domain.lower : ℝ)
      (primary.request.declaration.domain.upper : ℝ)) :
    let declared := primary.request.declaration
    HasDerivAt declared.primal.at (reference.packet.report.primalDerivative.at point) point ∧
    HasDerivAt declared.approximation.at (reference.packet.report.approximationDerivative.at point) point ∧
    |declared.approximation.at point - declared.primal.at point| ≤ (primary.request.maximumForward : ℝ) ∧
    |reference.packet.report.approximationDerivative.at point - reference.packet.report.primalDerivative.at point| ≤
      (primary.request.maximumDerivative : ℝ) := by
  have errors := primary.real_errors inDomain
  have limits := primary.independent_limits
  rw [← bound.exact_reference_report]
  exact ⟨errors.1, errors.2.1, errors.2.2.1.trans limits.1, errors.2.2.2.trans limits.2⟩

#print axioms Pair.exact_reference_report
#print axioms Pair.separate_error_inequalities

end GeoLean.Statistics.FrontierDerivative
