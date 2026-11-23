import GeoLean.Statistics.FrontierClaim
import GeoLean.Dynamics.ModelRelationLimits

/-! Same-subject evidence for finite, ordered limit, and static relations. -/
namespace GeoLean.Statistics.FrontierModelRelation

open GeoLean.General (SourceIndex)
open GeoLean.Dynamics.ModelRelationLimits
open GeoLean.Wire (Limits)
open FrontierClaim (NativeScope MethodOriginals Route)

def route : Mode → Route
  | .finite .. => .finiteRelation
  | .iterated _ => .orderedLimit
  | .static _ => .staticConstraint

def nativeScope {requestBytes reportBytes : List UInt8} {limits : Limits}
    (checked : OriginalCertificate requestBytes reportBytes limits) (candidate : SourceIndex)
    (originals : MethodOriginals) : NativeScope :=
  let selected := checked.requested
  ⟨⟨route selected.mode, candidate, selected.targetModel, selected.observableMap⟩,
    originals, requestBytes, reportBytes⟩

variable {primaryRequest primaryReport referenceRequest referenceReport : List UInt8} {limits : Limits}

structure Pair (review : FrontierClaim.Review)
    (primary : OriginalCertificate primaryRequest primaryReport limits)
    (reference : OriginalCertificate referenceRequest referenceReport limits)
    (primaryCandidate referenceCandidate : SourceIndex) (primaryOriginals referenceOriginals : MethodOriginals) :
    Prop where
  source : FrontierClaim.Bound review
    (nativeScope primary primaryCandidate primaryOriginals) (nativeScope reference referenceCandidate referenceOriginals)
  same_relation : primary.requested = reference.requested

inductive Failure where
  | source (failure : FrontierClaim.Failure)
  | changedRelationOrRegime
  deriving DecidableEq, Repr

def bind (certificate : FrontierClaim.Certificate original limits)
    (primary : OriginalCertificate primaryRequest primaryReport limits)
    (reference : OriginalCertificate referenceRequest referenceReport limits)
    (primaryCandidate referenceCandidate : SourceIndex) (primaryOriginals referenceOriginals : MethodOriginals) :
    Except Failure {checked : FrontierClaim.Certificate original limits //
      Pair checked.review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals} := do
  let bound ← (certificate.bind (nativeScope primary primaryCandidate primaryOriginals)
    (nativeScope reference referenceCandidate referenceOriginals)).mapError .source
  if same : primary.requested = reference.requested then
    return ⟨bound.val, bound.property, same⟩
  else .error .changedRelationOrRegime

variable {review : FrontierClaim.Review}
  {primary : OriginalCertificate primaryRequest primaryReport limits}
  {reference : OriginalCertificate referenceRequest referenceReport limits}
  {primaryCandidate referenceCandidate : SourceIndex} {primaryOriginals referenceOriginals : MethodOriginals}

theorem Pair.same_exact_relation
    (bound : Pair review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals) :
    primary.packet.report = reference.packet.report ∧ reference.packet.report.Sound primary.requested.mode := by
  have mode := congrArg Declaration.mode bound.same_relation
  exact ⟨primary.checked.exact_report.trans ((congrArg Mode.report mode).trans reference.checked.exact_report.symm),
    mode.symm ▸ reference.mathematical_result⟩

theorem Pair.exact_limit_order
    (bound : Pair review primary reference primaryCandidate referenceCandidate primaryOriginals referenceOriginals)
    {order : LimitOrder} (selected : primary.requested.mode = .iterated order) :
    reference.requested.mode = .iterated order ∧ reference.packet.report = .limit order.value := by
  have original : reference.requested.mode = .iterated order :=
    (congrArg Declaration.mode bound.same_relation).symm.trans selected
  exact ⟨original, reference.checked.exact_report.trans (congrArg Mode.report original)⟩

#print axioms Pair.same_exact_relation
#print axioms Pair.exact_limit_order

end GeoLean.Statistics.FrontierModelRelation
