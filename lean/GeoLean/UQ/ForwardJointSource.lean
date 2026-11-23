import GeoLean.UQ.ForwardJointExecution
import GeoLean.Statistics.StatisticalProgramReplay

/-! Reopen the original forward result and dependent risk plan under one
approved companion request. SHA-256 and authorization remain host premises. -/
namespace GeoLean.UQ.ForwardJointSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.UQ.ForwardJointExecution (Roles Application dependent_output_coverage)
open GeoLean.Wire
open MeasureTheory Set

structure Selection where
  candidate : SourceIndex
  forwardSource : SourceIndex
  forwardRequest : SourceIndex
  inputLaw : SourceIndex
  pushforward : SourceIndex
  jointLaw : SourceIndex
  riskRequest : SourceIndex
  riskReport : SourceIndex
  roles : Roles
  maximumRisk : ℚ
  deriving DecidableEq

structure Projection where
  chargedRisk : ℚ
  coverageLower : ℚ
  certified : ForwardSource.Interval
  requested : ForwardSource.Interval
  deriving DecidableEq

structure Packet where
  selected : Selection
  result : Projection

private def reference? (fields : List (String × Value)) (key : String) : Option SourceIndex :=
  Fields.field? fields key >>= decodeSourceReference

private def roles? (value : Value) : Option Roles := do
  let fields ← Fields.object? ["reference", "distribution", "sampling", "discretization", "solver",
    "surrogate", "numerical"] value
  return ⟨← reference? fields "reference", ← reference? fields "distribution", ← reference? fields "sampling",
    ← reference? fields "discretization", ← reference? fields "solver", ← reference? fields "surrogate",
    ← reference? fields "numerical"⟩

def decodeSelection (bits : ℕ) (value : Value) : Option Selection := do
  let fields ← Fields.object? ["format", "candidate", "forward_source", "forward_request", "input_law",
    "pushforward", "joint_law", "risk_request", "risk_report", "roles", "maximum_risk"] value
  Fields.literal? "geolean-forward-execution-risk-request/1" (← Fields.field? fields "format")
  return ⟨← reference? fields "candidate", ← reference? fields "forward_source", ← reference? fields "forward_request",
    ← reference? fields "input_law", ← reference? fields "pushforward", ← reference? fields "joint_law",
    ← reference? fields "risk_request", ← reference? fields "risk_report",
    ← roles? (← Fields.field? fields "roles"), ← Fields.rational? bits (← Fields.field? fields "maximum_risk")⟩

private def projection? (bits : ℕ) (value : Value) : Option Projection := do
  let fields ← Fields.object? ["charged_risk", "coverage_lower", "certified", "requested"] value
  return ⟨← Fields.rational? bits (← Fields.field? fields "charged_risk"),
    ← Fields.rational? bits (← Fields.field? fields "coverage_lower"),
    ← ForwardSource.decodeInterval bits (← Fields.field? fields "certified"),
    ← ForwardSource.decodeInterval bits (← Fields.field? fields "requested")⟩

def decodePacket (bits : ℕ) (value : Value) : Option Packet := do
  let fields ← Fields.object? ["format", "selected", "result"] value
  Fields.literal? "geolean-forward-execution-risk-result/1" (← Fields.field? fields "format")
  return ⟨← decodeSelection bits (← Fields.field? fields "selected"),
    ← projection? bits (← Fields.field? fields "result")⟩

/-- Independently measured identities of the files without a digest argument
in their native certificate types. -/
structure Pins where
  candidate : SourceIndex
  forwardRequest : SourceIndex
  riskRequest : SourceIndex
  riskReport : SourceIndex

private def matchesBytes (original : SourceIndex) (digest : String) (bytes : List UInt8) : Prop :=
  original.digest = digest ∧ original.bytes = bytes.length

private instance (original : SourceIndex) (digest : String) (bytes : List UInt8) :
    Decidable (matchesBytes original digest bytes) := by
  unfold matchesBytes
  infer_instance

variable {forwardSource forwardRequest inputLawBytes pushforwardBytes riskRequest riskReport : List UInt8}
  {limits : Limits} {bits : ℕ} {sourceDigest lawDigest pushDigest : String}

def Selection.BindsForward (selected : Selection) (pins : Pins)
    (_forward : ForwardSource.OriginalCertificate forwardSource forwardRequest inputLawBytes pushforwardBytes
      limits bits sourceDigest lawDigest pushDigest) : Prop :=
  selected.candidate = pins.candidate ∧ matchesBytes selected.forwardSource sourceDigest forwardSource ∧
    selected.forwardRequest = pins.forwardRequest ∧ selected.forwardRequest.bytes = forwardRequest.length ∧
    matchesBytes selected.inputLaw lawDigest inputLawBytes ∧
    matchesBytes selected.pushforward pushDigest pushforwardBytes

instance (selected : Selection) (pins : Pins)
    (forward : ForwardSource.OriginalCertificate forwardSource forwardRequest inputLawBytes pushforwardBytes
      limits bits sourceDigest lawDigest pushDigest) : Decidable (selected.BindsForward pins forward) := by
  unfold Selection.BindsForward
  infer_instance

def Selection.BindsRisk (selected : Selection) (pins : Pins)
    (risk : GeoLean.Statistics.DependentRiskSource.OriginalCertificate riskRequest riskReport limits) : Prop :=
  selected.jointLaw = risk.selected.law ∧
    selected.riskRequest = pins.riskRequest ∧ selected.riskRequest.bytes = riskRequest.length ∧
    selected.riskReport = pins.riskReport ∧ selected.riskReport.bytes = riskReport.length

instance (selected : Selection) (pins : Pins)
    (risk : GeoLean.Statistics.DependentRiskSource.OriginalCertificate riskRequest riskReport limits) :
    Decidable (selected.BindsRisk pins risk) := by
  unfold Selection.BindsRisk
  infer_instance

def project (forward : ForwardSource.OriginalCertificate forwardSource forwardRequest inputLawBytes pushforwardBytes
    limits bits sourceDigest lawDigest pushDigest)
    (risk : GeoLean.Statistics.DependentRiskSource.OriginalCertificate riskRequest riskReport limits) : Projection :=
  ⟨risk.packet.report.failureUpper, risk.packet.report.successLower, forward.packet.profile.certified,
    ⟨-forward.claim.endToEndUpper, forward.claim.endToEndUpper⟩⟩

structure Certificate (requestBytes reportBytes : List UInt8) (pins : Pins)
    (forward : ForwardSource.OriginalCertificate forwardSource forwardRequest inputLawBytes pushforwardBytes
      limits bits sourceDigest lawDigest pushDigest)
    (risk : GeoLean.Statistics.DependentRiskSource.OriginalCertificate riskRequest riskReport limits) where
  selected : Selection
  packet : Packet
  original_request : Fields.decodeBytes (decodeSelection bits) requestBytes limits = some selected
  original_report : Fields.decodeBytes (decodePacket bits) reportBytes limits = some packet
  exact_selection : packet.selected = selected
  bound_forward : selected.BindsForward pins forward
  bound_risk : selected.BindsRisk pins risk
  roles_exact : selected.roles.Matches risk.selected
  exact_budget : risk.selected.maximumRisk = selected.maximumRisk ∧ selected.maximumRisk ≤ forward.claim.totalRiskUpper
  exact_result : packet.result = project forward risk

inductive Failure where
  | requestRejected
  | reportRejected
  | selectionMismatch
  | forwardOriginalMismatch
  | riskOriginalMismatch
  | eventRolesMismatch
  | riskCeilingMismatch
  | projectionMismatch
  deriving DecidableEq, Repr

def replay (requestBytes reportBytes : List UInt8) (pins : Pins)
    (forward : ForwardSource.OriginalCertificate forwardSource forwardRequest inputLawBytes pushforwardBytes
      limits bits sourceDigest lawDigest pushDigest)
    (risk : GeoLean.Statistics.DependentRiskSource.OriginalCertificate riskRequest riskReport limits) :
    Except Failure (Certificate requestBytes reportBytes pins forward risk) :=
  match requestExact : Fields.decodeBytes (decodeSelection bits) requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    match reportExact : Fields.decodeBytes (decodePacket bits) reportBytes limits with
    | none => .error .reportRejected
    | some packet =>
      if same : packet.selected = selected then
        if exactForward : selected.BindsForward pins forward then
          if exactRisk : selected.BindsRisk pins risk then
            if roles : selected.roles.Matches risk.selected then
              if budget : risk.selected.maximumRisk = selected.maximumRisk ∧
                    selected.maximumRisk ≤ forward.claim.totalRiskUpper then
                if exact : packet.result = project forward risk then
                  .ok ⟨selected, packet, requestExact, reportExact, same, exactForward, exactRisk, roles, budget, exact⟩
                else .error .projectionMismatch
              else .error .riskCeilingMismatch
            else .error .eventRolesMismatch
          else .error .riskOriginalMismatch
        else .error .forwardOriginalMismatch
      else .error .selectionMismatch

variable {requestBytes reportBytes : List UInt8} {pins : Pins}
  {forward : ForwardSource.OriginalCertificate forwardSource forwardRequest inputLawBytes pushforwardBytes
    limits bits sourceDigest lawDigest pushDigest}
  {risk : GeoLean.Statistics.DependentRiskSource.OriginalCertificate riskRequest riskReport limits}

theorem Certificate.original_documents (checked : Certificate requestBytes reportBytes pins forward risk) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeSelection bits value = some checked.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodePacket bits value = some checked.packet) :=
  ⟨Fields.decodeBytes_sound checked.original_request, Fields.decodeBytes_sound checked.original_report⟩

theorem Certificate.requested_output_coverage {Ω : Type*} [MeasurableSpace Ω]
    (checked : Certificate requestBytes reportBytes pins forward risk)
    (selected : GeoLean.Statistics.DependentRiskSource.Interpretation (Ω := Ω) risk.selected)
    {inputLaw : Measure (ForwardExecution.Input forward.packet)} {input : Ω → ForwardExecution.Input forward.packet}
    {trace : Fin 7 → Ω → ℝ}
    (application : Application forward.packet checked.selected.roles selected inputLaw input trace) :
    (selected.law.map input = inputLaw) ∧
      (checked.packet.result.chargedRisk : ℝ) ≤ forward.claim.totalRiskUpper ∧
      (checked.packet.result.coverageLower : ℝ) ≤
        (selected.law.map (trace 6)).real (Icc (checked.packet.result.certified.lower : ℝ)
          (checked.packet.result.certified.upper : ℝ)) ∧
      (checked.packet.result.coverageLower : ℝ) ≤
        (selected.law.map (trace 6)).real (Icc (checked.packet.result.requested.lower : ℝ)
          (checked.packet.result.requested.upper : ℝ)) := by
  letI := selected.probability
  obtain ⟨marginal, coverage⟩ :=
    dependent_output_coverage forward.numeric_valid checked.roles_exact risk.checked.valid selected application
  have bound : risk.selected.total ≤ forward.claim.totalRiskUpper :=
    risk.checked.valid.2.2.2.2.2.1.trans (checked.exact_budget.1.trans_le checked.exact_budget.2)
  rw [checked.exact_result]
  change selected.law.map input = inputLaw ∧ (risk.packet.report.failureUpper : ℝ) ≤ forward.claim.totalRiskUpper ∧
    (risk.packet.report.successLower : ℝ) ≤ (selected.law.map (trace 6)).real (ForwardExecution.certified forward.packet) ∧
    (risk.packet.report.successLower : ℝ) ≤
      (selected.law.map (trace 6)).real (Icc ((-forward.claim.endToEndUpper : ℚ) : ℝ) (forward.claim.endToEndUpper : ℝ))
  rw [risk.checked.exact_report]
  have upgrade : (selected.law.map (trace 6)).real (ForwardExecution.certified forward.packet) ≤
      (selected.law.map (trace 6)).real (Icc (-(forward.claim.endToEndUpper : ℝ)) (forward.claim.endToEndUpper : ℝ)) :=
    measureReal_mono (ForwardExecution.certified_subset_request forward)
  simp only [GeoLean.Statistics.DependentRiskSource.Declaration.report, Rat.cast_sub, Rat.cast_one, Rat.cast_neg]
  exact ⟨marginal, by exact_mod_cast bound, coverage, coverage.trans upgrade⟩

#print axioms Certificate.original_documents
#print axioms Certificate.requested_output_coverage

end GeoLean.UQ.ForwardJointSource
