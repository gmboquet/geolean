import GeoLean.Statistics.FrontierClaim
import GeoLean.Dynamics.DoublingHorizon

/-! Exact initial and law targets for separate long-horizon claims. -/
namespace GeoLean.Statistics.FrontierHorizon

open GeoLean.General (SourceIndex)
open GeoLean.Dynamics.DoublingHorizon
open GeoLean.Wire (Limits)
open FrontierClaim (NativeScope MethodOriginals Route)

def route : Target → Route
  | .sameInitial _ => .sameInitialOrbit
  | .uniformMean => .invariantAverage
  | .finiteHistory .. => .finiteHistory
  | .firstCrossing .. => .transition

def nativeScope {requestBytes reportBytes : List UInt8} {limits : Limits} {maximumSteps : ℕ}
    (checked : OriginalCertificate requestBytes reportBytes limits maximumSteps) (candidate : SourceIndex)
    (originals : MethodOriginals) : NativeScope :=
  let selected := checked.requested
  ⟨⟨route selected.target, candidate, selected.initialOrLaw, selected.observable⟩,
    originals, requestBytes, reportBytes⟩

variable {primaryRequest primaryReport referenceRequest referenceReport : List UInt8} {limits : Limits}
  {primaryMaximum referenceMaximum : ℕ}

structure Pair (review : FrontierClaim.Review)
    (primary : OriginalCertificate primaryRequest primaryReport limits primaryMaximum)
    (reference : OriginalCertificate referenceRequest referenceReport limits referenceMaximum)
    (primaryCandidate referenceCandidate : SourceIndex) (primaryOriginals referenceOriginals : MethodOriginals) :
    Prop where
  source : FrontierClaim.Bound review
    (nativeScope primary primaryCandidate primaryOriginals) (nativeScope reference referenceCandidate referenceOriginals)
  same_horizon : primary.requested = reference.requested

inductive Failure where
  | source (failure : FrontierClaim.Failure)
  | changedTargetWindowOrLaw
  deriving DecidableEq, Repr

def bind (certificate : FrontierClaim.Certificate original limits)
    (primary : OriginalCertificate primaryRequest primaryReport limits primaryMaximum)
    (reference : OriginalCertificate referenceRequest referenceReport limits referenceMaximum)
    (primaryCandidate referenceCandidate : SourceIndex) (primaryOriginals referenceOriginals : MethodOriginals) :
    Except Failure {checked : FrontierClaim.Certificate original limits //
      Pair checked.review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals} := do
  let bound ← (certificate.bind (nativeScope primary primaryCandidate primaryOriginals)
    (nativeScope reference referenceCandidate referenceOriginals)).mapError .source
  if same : primary.requested = reference.requested then
    return ⟨bound.val, bound.property, same⟩
  else .error .changedTargetWindowOrLaw

variable {review : FrontierClaim.Review}
  {primary : OriginalCertificate primaryRequest primaryReport limits primaryMaximum}
  {reference : OriginalCertificate referenceRequest referenceReport limits referenceMaximum}
  {primaryCandidate referenceCandidate : SourceIndex} {primaryOriginals referenceOriginals : MethodOriginals}

theorem Pair.same_horizon_result
    (bound : Pair review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals) :
    primary.packet.report = reference.packet.report ∧ reference.packet.report.Sound primary.requested.target := by
  have target := congrArg Declaration.target bound.same_horizon
  exact ⟨primary.checked.exact_report.trans ((congrArg Target.report target).trans reference.checked.exact_report.symm),
    target.symm ▸ reference.mathematical_result⟩

theorem Pair.invariant_authority_requires_ensemble
    (bound : Pair review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals)
    (stationary : reference.requested.lawStatus = .uniformInvariant) :
    primary.requested.target = .uniformMean ∧ primary.requested.authority = .invariantProbability := by
  have sameLaw : primary.requested.lawStatus = .uniformInvariant :=
    (congrArg Declaration.lawStatus bound.same_horizon).trans stationary
  have law := primary.checked.exact_law.symm.trans sameLaw
  have target : primary.requested.target = .uniformMean := by
    cases selected : primary.requested.target <;> simp_all [Target.lawStatus]
  exact ⟨target, primary.checked.exact_authority.trans (congrArg Target.authority target)⟩

#print axioms Pair.same_horizon_result
#print axioms Pair.invariant_authority_requires_ensemble

end GeoLean.Statistics.FrontierHorizon
