import GeoLean.UQ.PilotUncertaintyRoster
import GeoLean.UQ.PilotJointForward

/-! Reconstruct the selected forward originals for one registered scope.
The separate branch proof binds all retained rows to one original risk
declaration and its actual joint execution. -/
namespace GeoLean.UQ.PilotForwardEvidence

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource (OriginalCertificate)
open GeoLean.UQ.ForwardJointExecution (Roles)
open GeoLean.Wire (Limits)
open PilotUncertaintyUtility
open PilotUncertaintyRoster (Row)

structure Identities where
  candidate : SourceIndex
  source : SourceIndex
  request : SourceIndex
  inputLaw : SourceIndex
  pushforward : SourceIndex
  deriving DecidableEq

structure Originals where
  source : List UInt8
  request : List UInt8
  inputLaw : List UInt8
  pushforward : List UInt8
  measured : Identities

def Originals.ExactLengths (originals : Originals) : Prop :=
  originals.measured.source.bytes = originals.source.length ∧
    originals.measured.request.bytes = originals.request.length ∧
    originals.measured.inputLaw.bytes = originals.inputLaw.length ∧
    originals.measured.pushforward.bytes = originals.pushforward.length

instance (originals : Originals) : Decidable originals.ExactLengths := by
  unfold Originals.ExactLengths
  infer_instance

structure Selection where
  scope : Scope
  approved : Identities
  roles : Roles
  deriving DecidableEq

private abbrev Forward (originals : Originals) (limits : Limits) (bits : ℕ) :=
  ForwardSource.OriginalCertificate originals.source originals.request originals.inputLaw originals.pushforward
    limits bits originals.measured.source.digest originals.measured.inputLaw.digest originals.measured.pushforward.digest

variable {riskRequest riskReport : List UInt8} {limits : Limits}
  {risk : OriginalCertificate riskRequest riskReport limits}

structure Certificate (row : Row) (selected : Selection) (originals : Originals) (bits : ℕ)
    (risk : OriginalCertificate riskRequest riskReport limits) where
  source : Forward originals limits bits
  exact_scope : row.criterion.scope = selected.scope
  exact_originals : selected.approved = originals.measured
  exact_lengths : originals.ExactLengths
  exact_interval : row.observed.forward = source.packet.profile.certified
  exact_coverage : row.observed.coverageLower = risk.packet.report.successLower
  risk_within_request : risk.selected.total ≤ source.claim.totalRiskUpper

inductive Failure
  | scopeMismatch
  | originalMismatch
  | forwardRejected
  | intervalMismatch
  | coverageMismatch
  | riskExceeded
  deriving DecidableEq, Repr

def replay (row : Row) (selected : Selection) (originals : Originals) (bits : ℕ)
    (risk : OriginalCertificate riskRequest riskReport limits) :
    Except Failure (Certificate row selected originals bits risk) := do
  if scope : row.criterion.scope = selected.scope then
    if identities : selected.approved = originals.measured ∧ originals.ExactLengths then
      let some source := ForwardSource.replay originals.source originals.request originals.inputLaw originals.pushforward
        limits bits originals.measured.source.digest originals.measured.inputLaw.digest
        originals.measured.pushforward.digest | throw .forwardRejected
      if width : row.observed.forward = source.packet.profile.certified then
        if coverage : row.observed.coverageLower = risk.packet.report.successLower then
          if budget : risk.selected.total ≤ source.claim.totalRiskUpper then
            pure ⟨source, scope, identities.1, identities.2, width, coverage, budget⟩
          else throw .riskExceeded
        else throw .coverageMismatch
      else throw .intervalMismatch
    else throw .originalMismatch
  else throw .scopeMismatch

theorem Certificate.original_forward {row selected originals bits}
    (checked : Certificate row selected originals bits risk) :
    ForwardSource.Meaning originals.source originals.request originals.inputLaw originals.pushforward
      limits bits originals.measured.source.digest originals.measured.inputLaw.digest originals.measured.pushforward.digest :=
  checked.source.source_meaning

theorem Certificate.precision {row selected originals bits}
    (checked : Certificate row selected originals bits risk) (passes : row.decisions.Useful) :
    width checked.source.packet.profile.certified ≤ row.criterion.maximumForwardWidth ∧
      row.criterion.minimumCoverage ≤ risk.packet.report.successLower := by
  obtain ⟨coverage, precision, _⟩ := (evaluate_useful_iff row.criterion row.observed).mp passes
  exact ⟨checked.exact_interval ▸ precision, checked.exact_coverage ▸ coverage⟩

#print axioms Certificate.original_forward
#print axioms Certificate.precision

end GeoLean.UQ.PilotForwardEvidence
