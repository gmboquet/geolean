import GeoLean.UQ.PilotForwardEvidence

/-! A single selected risk declaration and its actual interpretation cover
the entire forward output roster of a registered pilot branch. -/
namespace GeoLean.UQ.PilotBranchEvidence

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource
open GeoLean.UQ.ForwardExecution (Input)
open GeoLean.UQ.ForwardJointExecution (Application)
open GeoLean.Wire (Limits)
open PilotUncertaintyUtility (Scope)
open PilotUncertaintyRoster (Row)
open MeasureTheory

structure Branch where
  graph : SourceIndex
  history : String
  prior : String
  mode : String
  deriving DecidableEq

def branchOf (scope : Scope) : Branch :=
  ⟨scope.graph, scope.history, scope.prior, scope.mode⟩

structure RiskIdentities where
  law : SourceIndex
  request : SourceIndex
  report : SourceIndex
  deriving DecidableEq

structure Originals where
  jointLaw : List UInt8
  request : List UInt8
  report : List UInt8
  measured : RiskIdentities

def Originals.ExactLengths (originals : Originals) : Prop :=
  originals.measured.law.bytes = originals.jointLaw.length ∧
    originals.measured.request.bytes = originals.request.length ∧
    originals.measured.report.bytes = originals.report.length

instance (originals : Originals) : Decidable originals.ExactLengths := by
  unfold Originals.ExactLengths
  infer_instance

structure Selection where
  branch : Branch
  originals : RiskIdentities
  deriving DecidableEq

structure RiskCertificate (selected : Selection) (originals : Originals) (limits : Limits) where
  risk : OriginalCertificate originals.request originals.report limits
  exact_originals : selected.originals = originals.measured
  exact_lengths : originals.ExactLengths
  exact_law : risk.selected.law = selected.originals.law

inductive Failure
  | originalMismatch
  | riskRejected (failure : GeoLean.Statistics.DependentRiskSource.Failure)
  | lawMismatch
  | emptyBranch
  | foreignBranch
  | roleRosterMismatch
  | duplicateEventDigest
  deriving DecidableEq, Repr

def replayRisk (selected : Selection) (originals : Originals) (limits : Limits) :
    Except Failure (RiskCertificate selected originals limits) := do
  if matched : selected.originals = originals.measured ∧ originals.ExactLengths then
    let risk ← (GeoLean.Statistics.DependentRiskSource.replay originals.request originals.report limits).mapError .riskRejected
    if law : risk.selected.law = selected.originals.law then
      pure ⟨risk, matched.1, matched.2, law⟩
    else throw .lawMismatch
  else throw .originalMismatch

structure Member {request report : List UInt8} {limits : Limits}
    (risk : OriginalCertificate request report limits) where
  row : Row
  selected : PilotForwardEvidence.Selection
  originals : PilotForwardEvidence.Originals
  bits : ℕ
  forward : PilotForwardEvidence.Certificate row selected originals bits risk

variable {selected : Selection} {originals : Originals} {limits : Limits} {n : ℕ}
  {approved : RiskCertificate selected originals limits}

structure Certificate (approved : RiskCertificate selected originals limits)
    (members : Fin n → Member approved.risk) : Type where
  nonempty : 0 < n
  branch_exact : ∀ i, branchOf (members i).row.criterion.scope = selected.branch
  exact_uses : approved.risk.selected.uses = (List.ofFn (fun index => (members index).selected.roles.events)).flatten
  no_duplicate_event_digest : (approved.risk.selected.events.map SourceIndex.digest).Nodup

def check (approved : RiskCertificate selected originals limits) (members : Fin n → Member approved.risk) :
    Except Failure (Certificate approved members) := do
  if present : 0 < n then
    if branch : ∀ i, branchOf (members i).row.criterion.scope = selected.branch then
      if roles : approved.risk.selected.uses = (List.ofFn (fun index => (members index).selected.roles.events)).flatten then
        if unique : (approved.risk.selected.events.map SourceIndex.digest).Nodup then
          pure ⟨present, branch, roles, unique⟩
        else throw .duplicateEventDigest
      else throw .roleRosterMismatch
    else throw .foreignBranch
  else throw .emptyBranch

variable {Ω : Type*} [MeasurableSpace Ω]
  {interpretation : Interpretation (Ω := Ω) approved.risk.selected}

structure Execution (interpretation : Interpretation (Ω := Ω) approved.risk.selected)
    (member : Member approved.risk) where
  law : Measure (Input member.forward.source.packet)
  input : Ω → Input member.forward.source.packet
  trace : Fin 7 → Ω → ℝ
  application : Application member.forward.source.packet member.selected.roles interpretation law input trace

def Execution.output {member : Member approved.risk}
    (run : Execution interpretation member) : PilotJointForward.Output interpretation :=
  ⟨member.forward.source.packet, member.selected.roles, run.law, run.input, run.trace,
    member.forward.source.numeric_valid, run.application⟩

/-- Retain every registered output in the simultaneous enclosure, including
    outputs whose separate usefulness criteria do not pass. -/
theorem Certificate.simultaneous_minimum_coverage_of_useful {members : Fin n → Member approved.risk}
    (checked : Certificate approved members)
    (run : ∀ index, Execution interpretation (members index)) :
    (∀ i, interpretation.law.map (run i).input = (run i).law) ∧
      ∀ i, (members i).row.decisions.Useful →
        ((members i).row.criterion.minimumCoverage : ℝ) ≤
          interpretation.law.real (PilotJointForward.jointlyEnclosed fun index => (run index).output) := by
  have exact : PilotJointForward.ExactUses (fun index => (run index).output) :=
    ⟨checked.exact_uses, checked.no_duplicate_event_digest⟩
  obtain ⟨marginals, joint⟩ := PilotJointForward.dependent_pilot_coverage
    (fun index => (run index).output) exact approved.risk.checked.valid
  refine ⟨marginals, fun i passing => ?_⟩
  have registered := ((members i).forward.precision passing).2
  rw [approved.risk.checked.exact_report] at registered
  exact (show ((members i).row.criterion.minimumCoverage : ℝ) ≤
    1 - (approved.risk.selected.total : ℝ) by exact_mod_cast registered).trans joint

theorem Certificate.simultaneous_minimum_coverage {members : Fin n → Member approved.risk}
    (checked : Certificate approved members)
    (run : ∀ index, Execution interpretation (members index))
    (passing : ∀ i, (members i).row.decisions.Useful) :
    (∀ i, interpretation.law.map (run i).input = (run i).law) ∧
      ∀ i, ((members i).row.criterion.minimumCoverage : ℝ) ≤
        interpretation.law.real (PilotJointForward.jointlyEnclosed fun index => (run index).output) := by
  obtain ⟨marginals, coverage⟩ := checked.simultaneous_minimum_coverage_of_useful run
  exact ⟨marginals, fun i => coverage i (passing i)⟩

#print axioms Certificate.simultaneous_minimum_coverage_of_useful
#print axioms Certificate.simultaneous_minimum_coverage

end GeoLean.UQ.PilotBranchEvidence
