import GeoLean.Statistics.MeasuredGainPromotion
import GeoLean.Statistics.StatisticalProgramReplay

/-! Strict original matched comparison and separate review projections. -/
namespace GeoLean.Statistics.MeasuredGainSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.MeasuredGain
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference decodeBand)
open GeoLean.Wire
open MeasureTheory

structure TrialSelection where
  registration : Registration
  weights : List (SourceIndex × ℚ)
  primary : Axis
  regressions : List Axis
  deriving DecidableEq

structure Selection where
  discovery : TrialSelection
  followUp : Option TrialSelection
  formalPolicy : SourceIndex
  rewardPolicy : SourceIndex
  transitionPolicy : SourceIndex
  deriving DecidableEq

structure AxisProjection where
  axis : Axis
  rows : List ScoreRow
  band : Band
  verdict : Verdict
  deriving DecidableEq

structure TrialProjection where
  journalRequest : SourceIndex
  journalReport : SourceIndex
  reservation : SourceIndex
  trace : SourceIndex
  reserved : ℕ
  exposure : ℕ
  pair : Pair
  attempts : List BlockAttempt
  axes : List AxisProjection
  verdict : Verdict
  deriving DecidableEq

structure ConfirmedProjection where
  trial : TrialProjection
  approval : SourceIndex
  reviewer : SourceIndex
  policy : SamplingPolicy
  discoveryReleasedAt : ℕ
  familyRisk : ℚ
  deriving DecidableEq

inductive ValidityProjection where
  | verified (original checker claim candidate : SourceIndex)
  | refused (reason : SourceIndex)
  deriving DecidableEq

inductive RewardProjection where
  | eligible (approval policy validity campaign feedback : SourceIndex) (reward : String) (decidedAt : ℕ)
  | held (reason : SourceIndex)
  deriving DecidableEq

inductive UpdateProjection where
  | authorized (scope approval : SourceIndex) (update : CheckpointUpdate)
  | declined (reason : SourceIndex)
  deriving DecidableEq

structure Packet where
  selected : Selection
  discovery : TrialProjection
  followUp : Option ConfirmedProjection
  validity : ValidityProjection
  reward : RewardProjection
  gain : Verdict
  update : UpdateProjection
  deriving DecidableEq

private abbrev count? := Fields.natural? 9223372036854775807
private abbrev rational? := Fields.rational? 256

private def optional? {α : Type} (decode : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => (decode value).map some

private def ref? (fields : List (String × Value)) (name : String) : Option SourceIndex := do
  decodeSourceReference (← Fields.field? fields name)

private def refs? (fields : List (String × Value)) (name : String) : Option (List SourceIndex) := do
  Fields.array? decodeSourceReference (← Fields.field? fields name)

private def number? (fields : List (String × Value)) (name : String) : Option ℕ := do
  count? (← Fields.field? fields name)

private def rat? (fields : List (String × Value)) (name : String) : Option ℚ := do
  rational? (← Fields.field? fields name)

private def resource? (value : Value) : Option Resources := do
  let fields ← Fields.object? ["wall", "cpu", "peak", "read", "attempts"] value
  return ⟨← number? fields "wall", ← number? fields "cpu", ← number? fields "peak", ← number? fields "read",
    ← number? fields "attempts"⟩

private def conditions? (value : Value) : Option Conditions := do
  let fields ← Fields.object? ["protocol", "evaluator", "metric", "task_family", "cases", "access_policy",
    "eligible_inputs", "platform", "resource_method", "ceiling"] value
  return ⟨← ref? fields "protocol", ← ref? fields "evaluator", ← ref? fields "metric", ← ref? fields "task_family",
    ← refs? fields "cases", ← ref? fields "access_policy", ← refs? fields "eligible_inputs", ← ref? fields "platform",
    ← ref? fields "resource_method", ← resource? (← Fields.field? fields "ceiling")⟩

private def registration? (value : Value) : Option Registration := do
  let fields ← Fields.object? ["original", "campaign", "comparison", "baseline", "candidate", "conditions",
    "frozen_at"] value
  return ⟨← ref? fields "original", ← ref? fields "campaign", ← ref? fields "comparison", ← ref? fields "baseline",
    ← ref? fields "candidate", ← conditions? (← Fields.field? fields "conditions"), ← number? fields "frozen_at"⟩

private def axis? (value : Value) : Option Axis := do
  let fields ← Fields.object? ["original", "direction", "minimum_gain"] value
  let direction ← match ← Fields.field? fields "direction" with
    | .string "maximize" => some InferenceTarget.Direction.maximize
    | .string "minimize" => some InferenceTarget.Direction.minimize
    | _ => none
  return ⟨← ref? fields "original", direction, ← rat? fields "minimum_gain"⟩

private def weight? (value : Value) : Option (SourceIndex × ℚ) := do
  let fields ← Fields.object? ["block", "weight"] value
  return (← ref? fields "block", ← rat? fields "weight")

private def trialSelection? (value : Value) : Option TrialSelection := do
  let fields ← Fields.object? ["registration", "weights", "primary", "regressions"] value
  return ⟨← registration? (← Fields.field? fields "registration"),
    ← Fields.array? weight? (← Fields.field? fields "weights"), ← axis? (← Fields.field? fields "primary"),
    ← Fields.array? axis? (← Fields.field? fields "regressions")⟩

def decodeSelection (value : Value) : Option Selection := do
  let fields ← Fields.object? ["format", "discovery", "confirmation", "formal_policy", "reward_policy",
    "transition_policy"] value
  Fields.literal? "geolean-measured-gain-request/1" (← Fields.field? fields "format")
  return ⟨← trialSelection? (← Fields.field? fields "discovery"),
    ← optional? trialSelection? (← Fields.field? fields "confirmation"),
    ← ref? fields "formal_policy", ← ref? fields "reward_policy", ← ref? fields "transition_policy"⟩

private def arm? : Value → Option Arm
  | .string "baseline" => some .baseline
  | .string "candidate" => some .candidate
  | _ => none

private def disposition? (value : Value) : Option Disposition := do
  let fields ← Fields.object? ["kind", "original"] value
  let original ← ref? fields "original"
  match ← Fields.field? fields "kind" with
  | .string "completed" => return .completed original
  | .string "failed" => return .failed original
  | .string "interrupted" => return .interrupted original
  | _ => none

private def observation? (value : Value) : Option Observation := do
  let fields ← Fields.object? ["original", "observer", "selected", "arm", "checkpoint", "conditions", "read_inputs",
    "started", "finished", "recorded", "usage_original", "used", "disposition"] value
  return ⟨← ref? fields "original", ← ref? fields "observer", ← ref? fields "selected",
    ← arm? (← Fields.field? fields "arm"), ← ref? fields "checkpoint",
    ← conditions? (← Fields.field? fields "conditions"), ← refs? fields "read_inputs", ← number? fields "started",
    ← number? fields "finished", ← number? fields "recorded", ← ref? fields "usage_original",
    ← resource? (← Fields.field? fields "used"), ← disposition? (← Fields.field? fields "disposition")⟩

private def pair? (value : Value) : Option Pair := do
  let fields ← Fields.object? ["baseline", "candidate"] value
  return ⟨← observation? (← Fields.field? fields "baseline"), ← observation? (← Fields.field? fields "candidate")⟩

private def capture? (value : Value) : Option BlockCapture := do
  let fields ← Fields.object? ["original", "arm_observation", "opened", "available", "observations"] value
  return ⟨← ref? fields "original", ← ref? fields "arm_observation", ← number? fields "opened",
    ← number? fields "available", ← refs? fields "observations"⟩

private def armAttempt? (value : Value) : Option ArmAttempt := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "unlaunched" =>
    let fields ← Fields.object? ["kind", "original"] value
    return .unlaunched (← ref? fields "original")
  | .string kind =>
    let fields ← Fields.object? ["kind", "original", "capture"] value
    let original ← ref? fields "original"
    let capture ← capture? (← Fields.field? fields "capture")
    match kind with
    | "completed" => return .completed capture original
    | "failed" => return .failed capture original
    | "interrupted" => return .interrupted capture original
    | _ => none
  | _ => none

private def attempt? (value : Value) : Option BlockAttempt := do
  let fields ← Fields.object? ["original", "block", "baseline", "candidate"] value
  return ⟨← ref? fields "original", ← CheckpointCampaignSource.decodeBlock (← Fields.field? fields "block"),
    ← armAttempt? (← Fields.field? fields "baseline"), ← armAttempt? (← Fields.field? fields "candidate")⟩

private def score? (value : Value) : Option Score := do
  let fields ← Fields.object? ["original", "output", "axis", "band"] value
  return ⟨← ref? fields "original", ← ref? fields "output", ← ref? fields "axis",
    ← decodeBand (← Fields.field? fields "band")⟩

private def scoreRow? (value : Value) : Option ScoreRow := do
  let fields ← Fields.object? ["attempt", "weight", "baseline", "candidate"] value
  return ⟨← attempt? (← Fields.field? fields "attempt"), ← rat? fields "weight",
    ← optional? score? (← Fields.field? fields "baseline"), ← optional? score? (← Fields.field? fields "candidate")⟩

private def verdict? : Value → Option Verdict
  | .string "met" => some .met
  | .string "adverse" => some .adverse
  | .string "unresolved" => some .unresolved
  | _ => none

private def axisProjection? (value : Value) : Option AxisProjection := do
  let fields ← Fields.object? ["axis", "rows", "band", "verdict"] value
  return ⟨← axis? (← Fields.field? fields "axis"), ← Fields.array? scoreRow? (← Fields.field? fields "rows"),
    ← decodeBand (← Fields.field? fields "band"), ← verdict? (← Fields.field? fields "verdict")⟩

private def trialProjection? (value : Value) : Option TrialProjection := do
  let fields ← Fields.object? ["journal_request", "journal_report", "reservation", "trace", "reserved", "exposure", "pair", "attempts",
    "axes", "verdict"] value
  return ⟨← ref? fields "journal_request", ← ref? fields "journal_report", ← ref? fields "reservation",
    ← ref? fields "trace", ← number? fields "reserved",
    ← number? fields "exposure", ← pair? (← Fields.field? fields "pair"),
    ← Fields.array? attempt? (← Fields.field? fields "attempts"),
    ← Fields.array? axisProjection? (← Fields.field? fields "axes"), ← verdict? (← Fields.field? fields "verdict")⟩

private def samplePolicy? (value : Value) : Option SamplingPolicy := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "fixed" =>
    let fields ← Fields.object? ["kind", "original", "blocks"] value
    return .fixed (← ref? fields "original") (← number? fields "blocks")
  | .string "registered" =>
    let fields ← Fields.object? ["kind", "original", "filtration"] value
    return .registered (← ref? fields "original") (← ref? fields "filtration")
  | _ => none

private def confirmed? (value : Value) : Option ConfirmedProjection := do
  let fields ← Fields.object? ["trial", "approval", "reviewer", "policy", "discovery_released_at", "family_risk"] value
  return ⟨← trialProjection? (← Fields.field? fields "trial"), ← ref? fields "approval", ← ref? fields "reviewer",
    ← samplePolicy? (← Fields.field? fields "policy"), ← number? fields "discovery_released_at",
    ← rat? fields "family_risk"⟩

private def validity? (value : Value) : Option ValidityProjection := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "verified" =>
    let fields ← Fields.object? ["kind", "original", "checker", "claim", "candidate"] value
    return .verified (← ref? fields "original") (← ref? fields "checker") (← ref? fields "claim")
      (← ref? fields "candidate")
  | .string "refused" =>
    let fields ← Fields.object? ["kind", "reason"] value
    return .refused (← ref? fields "reason")
  | _ => none

private def reward? (value : Value) : Option RewardProjection := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "eligible" =>
    let fields ← Fields.object? ["kind", "approval", "policy", "validity", "campaign", "feedback", "reward", "decided_at"] value
    let .string reward ← Fields.field? fields "reward" | none
    guard (!reward.isEmpty)
    return .eligible (← ref? fields "approval") (← ref? fields "policy") (← ref? fields "validity")
      (← ref? fields "campaign") (← ref? fields "feedback") reward (← number? fields "decided_at")
  | .string "held" =>
    let fields ← Fields.object? ["kind", "reason"] value
    return .held (← ref? fields "reason")
  | _ => none

private def checkpointUpdate? (value : Value) : Option CheckpointUpdate := do
  let fields ← Fields.object? ["original", "policy", "approver", "active_receipt", "previous", "successor", "rollback",
    "approved_at"] value
  return ⟨← ref? fields "original", ← ref? fields "policy", ← ref? fields "approver",
    ← ref? fields "active_receipt", ← ref? fields "previous", ← ref? fields "successor",
    ← ref? fields "rollback", ← number? fields "approved_at"⟩

private def update? (value : Value) : Option UpdateProjection := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "authorized" =>
    let fields ← Fields.object? ["kind", "scope", "approval", "update"] value
    return .authorized (← ref? fields "scope") (← ref? fields "approval")
      (← checkpointUpdate? (← Fields.field? fields "update"))
  | .string "declined" =>
    let fields ← Fields.object? ["kind", "reason"] value
    return .declined (← ref? fields "reason")
  | _ => none

def decodePacket (value : Value) : Option Packet := do
  let fields ← Fields.object? ["format", "selected", "discovery", "confirmation", "validity", "reward", "gain", "update"] value
  Fields.literal? "geolean-measured-gain-result/1" (← Fields.field? fields "format")
  return ⟨← decodeSelection (← Fields.field? fields "selected"), ← trialProjection? (← Fields.field? fields "discovery"),
    ← optional? confirmed? (← Fields.field? fields "confirmation"), ← validity? (← Fields.field? fields "validity"),
    ← reward? (← Fields.field? fields "reward"), ← verdict? (← Fields.field? fields "gain"),
    ← update? (← Fields.field? fields "update")⟩

def TrialSelection.Valid (selected : TrialSelection) : Prop :=
  selected.registration.conditions.Valid ∧ selected.weights.map Prod.fst = selected.registration.conditions.cases ∧
    (∀ entry ∈ selected.weights, 0 ≤ entry.2) ∧ (selected.weights.map Prod.snd).sum = 1 ∧
    0 < selected.primary.minimumGain ∧ ((selected.primary :: selected.regressions).map Axis.original).Nodup

instance (selected : TrialSelection) : Decidable selected.Valid := by
  unfold TrialSelection.Valid
  infer_instance

def Selection.Valid (selected : Selection) : Prop :=
  selected.discovery.Valid ∧ ∀ independently ∈ selected.followUp.toList, independently.Valid

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

def AxisProjection.Valid (axis : AxisProjection) (selected : TrialSelection) (attempts : List BlockAttempt) : Prop :=
  axis.rows.map ScoreRow.attempt = attempts ∧
    axis.rows.map (fun row => (row.attempt.block.original, row.weight)) = selected.weights ∧
    (∀ row ∈ axis.rows, row.Valid axis.axis) ∧ axis.band = weightedPairedBand axis.axis axis.rows ∧
    axis.verdict = compareBand axis.axis axis.band

instance (axis : AxisProjection) (selected : TrialSelection) (attempts : List BlockAttempt) :
    Decidable (axis.Valid selected attempts) := by
  unfold AxisProjection.Valid
  infer_instance

def TrialProjection.Valid (projection : TrialProjection) (selected : TrialSelection) : Prop :=
  projection.pair.Valid selected.registration ∧ selected.registration.frozenAt < projection.reserved ∧
    projection.reserved < projection.exposure ∧
    projection.attempts.map (fun row => row.block.original) = selected.registration.conditions.cases ∧
    (projection.attempts.map BlockAttempt.original).Nodup ∧
    (projection.attempts.map (fun row => row.block.dependence)).Nodup ∧
    (projection.attempts.map (fun row => row.block.support)).Nodup ∧
    (projection.attempts.flatMap (fun row => row.block.observations)).Nodup ∧
    (∀ row ∈ projection.attempts, row.block.observations ≠ []) ∧
    (∀ row ∈ projection.attempts,
      row.baseline.Valid projection.pair.baseline row.block projection.exposure ∧
      row.candidate.Valid projection.pair.candidate row.block projection.exposure) ∧
    projection.axes.map AxisProjection.axis = selected.primary :: selected.regressions ∧
    (∀ axis ∈ projection.axes, axis.Valid selected projection.attempts) ∧
    projection.verdict = compareAxes (projection.axes.map AxisProjection.verdict)

instance (projection : TrialProjection) (selected : TrialSelection) : Decidable (projection.Valid selected) := by
  unfold TrialProjection.Valid
  infer_instance

def TrialProjection.protectedInputs (projection : TrialProjection) : List SourceIndex :=
  projection.attempts.flatMap (fun attempt => attempt.block.observations)

def TrialProjection.physicalRoots (projection : TrialProjection) : List SourceIndex :=
  projection.attempts.map (fun attempt => attempt.block.dependence)

def TrialProjection.physicalSupports (projection : TrialProjection) : List CheckpointCampaign.PhysicalSupport :=
  projection.attempts.map (fun attempt => attempt.block.support)

private def RegisteredAlignment (first second : TrialSelection) : Prop :=
  let left := first.registration
  let right := second.registration
  left.baseline = right.baseline ∧ left.candidate = right.candidate ∧
    left.conditions.protocol = right.conditions.protocol ∧ left.conditions.evaluator = right.conditions.evaluator ∧
    left.conditions.metric = right.conditions.metric ∧ left.conditions.taskFamily = right.conditions.taskFamily ∧
    left.conditions.platform = right.conditions.platform ∧ left.conditions.resourceMethod = right.conditions.resourceMethod ∧
    left.conditions.ceiling = right.conditions.ceiling ∧ first.primary = second.primary ∧ first.regressions = second.regressions

instance (first second : TrialSelection) : Decidable (RegisteredAlignment first second) := by
  unfold RegisteredAlignment
  infer_instance

private def PolicyCountValid (count : ℕ) : SamplingPolicy → Prop
  | .fixed _ blocks => 0 < blocks ∧ blocks = count
  | .registered .. => True

private instance (count : ℕ) (policy : SamplingPolicy) : Decidable (PolicyCountValid count policy) := by
  cases policy <;> unfold PolicyCountValid <;> infer_instance

private def ConfirmedProjection.Valid (confirmed : ConfirmedProjection) (selected : Selection)
    (discovery : TrialProjection) : Prop :=
  match selected.followUp with
  | none => False
  | some followUp =>
    let early := discovery.pair
    confirmed.trial.Valid followUp ∧ RegisteredAlignment selected.discovery followUp ∧
      confirmed.reviewer ≠ early.baseline.observer ∧ confirmed.reviewer ≠ early.candidate.observer ∧
      early.baseline.recorded ≤ confirmed.discoveryReleasedAt ∧ early.candidate.recorded ≤ confirmed.discoveryReleasedAt ∧
      confirmed.discoveryReleasedAt < confirmed.trial.exposure ∧
      (∀ unit ∈ discovery.physicalRoots, unit ∉ confirmed.trial.physicalRoots) ∧
      (∀ support ∈ discovery.physicalSupports, support ∉ confirmed.trial.physicalSupports) ∧
      (∀ original ∈ discovery.protectedInputs ++ early.baseline.readInputs ++ early.candidate.readInputs,
        original ∉ confirmed.trial.protectedInputs) ∧
      PolicyCountValid confirmed.trial.attempts.length confirmed.policy ∧
      0 ≤ confirmed.familyRisk ∧ confirmed.familyRisk ≤ 1

instance (confirmed : ConfirmedProjection) (selected : Selection) (discovery : TrialProjection) :
    Decidable (confirmed.Valid selected discovery) := by
  unfold ConfirmedProjection.Valid
  split <;> infer_instance

def ValidityProjection.Matches (validity : ValidityProjection) (selected : Selection) : Prop :=
  match validity with
  | .verified _ _ claim candidate => claim = selected.formalPolicy ∧ candidate = selected.discovery.registration.candidate
  | .refused _ => True

instance (validity : ValidityProjection) (selected : Selection) : Decidable (validity.Matches selected) := by
  unfold ValidityProjection.Matches
  split <;> infer_instance

def RewardProjection.Matches (reward : RewardProjection) (validity : ValidityProjection) (selected : Selection) : Prop :=
  match reward, validity with
  | .held _, _ => True
  | .eligible _ policy exactValidity _ _ _ _, .verified original .. =>
    policy = selected.rewardPolicy ∧ exactValidity = original
  | _, _ => False

instance (reward : RewardProjection) (validity : ValidityProjection) (selected : Selection) :
    Decidable (reward.Matches validity selected) := by
  unfold RewardProjection.Matches
  split <;> infer_instance

def Packet.comparedGain (packet : Packet) : Verdict :=
  compareAxes [packet.discovery.verdict, (packet.followUp.map fun confirmed => confirmed.trial.verdict).getD .unresolved]

def Packet.UpdateMatches (packet : Packet) (selected : Selection) : Prop :=
  match packet.update, packet.reward, packet.followUp with
  | .declined _, _, _ => True
  | .authorized _ _ update, .eligible _ _ _ _ _ _ rewardTime, some confirmed =>
    let checkpoints := selected.discovery.registration
    packet.gain = .met ∧ update.policy = selected.transitionPolicy ∧ update.previous = checkpoints.baseline ∧
      update.successor = checkpoints.candidate ∧ update.rollback = update.previous ∧ update.successor ≠ update.previous ∧
      rewardTime ≤ update.approvedAt ∧ confirmed.trial.pair.baseline.recorded ≤ update.approvedAt ∧
      confirmed.trial.pair.candidate.recorded ≤ update.approvedAt
  | _, _, _ => False

instance (packet : Packet) (selected : Selection) : Decidable (packet.UpdateMatches selected) := by
  unfold Packet.UpdateMatches
  split <;> infer_instance

structure Certificate (requestBytes packetBytes : List UInt8) (limits : Limits) where
  selected : Selection
  packet : Packet
  request_exact : Fields.decodeBytes decodeSelection requestBytes limits = some selected
  packet_exact : Fields.decodeBytes decodePacket packetBytes limits = some packet
  selection_valid : selected.Valid
  same_selection : packet.selected = selected
  discovery_valid : packet.discovery.Valid selected.discovery
  confirmed_valid : ∀ confirmation ∈ packet.followUp.toList, confirmation.Valid selected packet.discovery
  exact_validity : packet.validity.Matches selected
  exact_reward : packet.reward.Matches packet.validity selected
  exact_gain : packet.gain = packet.comparedGain
  exact_update : packet.UpdateMatches selected

inductive Failure where
  | requestRejected
  | invalidSelection
  | packetRejected
  | selectionMismatch
  | discoveryMismatch
  | confirmationMismatch
  | validityMismatch
  | rewardMismatch
  | gainMismatch
  | updateMismatch
  | nativeMismatch
  deriving DecidableEq, Repr

def replay (requestBytes packetBytes : List UInt8) (limits : Limits) :
    Except Failure (Certificate requestBytes packetBytes limits) :=
  match requestExact : Fields.decodeBytes decodeSelection requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    if hSelection : selected.Valid then
      match packetExact : Fields.decodeBytes decodePacket packetBytes limits with
      | none => .error .packetRejected
      | some packet =>
        if hSame : packet.selected = selected then
          if hDiscovery : packet.discovery.Valid selected.discovery then
            if hConfirmation : ∀ confirmation ∈ packet.followUp.toList, confirmation.Valid selected packet.discovery then
              if hValidity : packet.validity.Matches selected then
                if hReward : packet.reward.Matches packet.validity selected then
                  if hGain : packet.gain = packet.comparedGain then
                    if hUpdate : packet.UpdateMatches selected then
                      .ok ⟨selected, packet, requestExact, packetExact, hSelection, hSame, hDiscovery, hConfirmation,
                        hValidity, hReward, hGain, hUpdate⟩
                    else .error .updateMismatch
                  else .error .gainMismatch
                else .error .rewardMismatch
              else .error .validityMismatch
            else .error .confirmationMismatch
          else .error .discoveryMismatch
        else .error .selectionMismatch
    else .error .invalidSelection

variable {requestBytes packetBytes : List UInt8} {limits : Limits}

theorem Certificate.original_documents (certificate : Certificate requestBytes packetBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeSelection value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument packetBytes value ∧ Grammar.Admissible limits packetBytes value ∧
      decodePacket value = some certificate.packet) :=
  ⟨Fields.decodeBytes_sound certificate.request_exact, Fields.decodeBytes_sound certificate.packet_exact⟩

def TrialSelection.fromTrial (trial : Trial) : TrialSelection :=
  ⟨trial.registered, trial.plan.weights, trial.plan.primary, trial.plan.regressions⟩

/-- The host authenticates the digest against the original reopened bytes.
The native projection retains both original identities and checks their sizes. -/
structure JournalPins (trial : Trial) where
  request : SourceIndex
  report : SourceIndex
  requestSize : request.bytes = trial.link.requestBytes.length
  reportSize : report.bytes = trial.link.reportBytes.length

def AxisProjection.fromReport (report : AxisReport plan trace) : AxisProjection :=
  ⟨report.axis, report.rows, report.band, report.verdict⟩

def TrialProjection.fromTrial (trial : Trial) (pins : JournalPins trial) : TrialProjection :=
  ⟨pins.request, pins.report, trial.link.reservation.original, trial.trace.original, trial.link.reservation.reservedAt,
    trial.link.exposure, trial.pair, trial.trace.attempts, trial.results.axes.map AxisProjection.fromReport,
    trial.results.verdict⟩

def ConfirmedProjection.fromReceipt {discovery confirmation : Trial} (receipt : Confirmation discovery confirmation)
    (pins : JournalPins confirmation) : ConfirmedProjection :=
  ⟨TrialProjection.fromTrial confirmation pins, receipt.approval, receipt.reviewer, receipt.policy,
    receipt.discoveryReleasedAt, confirmation.link.journal.report.conditionalFamilyLimit⟩

def ValidityProjection.fromValidity {trial : Trial} {qualification : Trial → Prop}
    (validity : FormalValidity trial qualification) : ValidityProjection :=
  .verified validity.original validity.checker validity.claim validity.candidate

def RewardProjection.fromReward {trial : Trial} {qualification : Trial → Prop}
    {feedbackPolicy : Trial → SourceIndex → Prop} {validity : FormalValidity trial qualification}
    (reward : RewardEligibility trial qualification feedbackPolicy validity) : RewardProjection :=
  .eligible reward.approval reward.policy reward.validityOriginal reward.original reward.feedback
    reward.row.outcome.reward reward.decidedAt

variable {discovery confirmation : Trial} {Ω : Type} [MeasurableSpace Ω]
  {receipt : Confirmation discovery confirmation} {meaning : ConditionalMeaning Ω receipt}
  {qualification : Trial → Prop} {feedbackPolicy : Trial → SourceIndex → Prop}
  {validity : FormalValidity discovery qualification}
  {reward : RewardEligibility discovery qualification feedbackPolicy validity} {gain : QualifiedGain meaning}
  {authorize : CheckpointUpdate → Prop}

def UpdateProjection.fromPromotion (promotion : Promotion reward gain authorize) : UpdateProjection :=
  .authorized promotion.scope promotion.approval promotion.update

/-- A verifier compares the entire packet with independent native projections.
Each scientific conclusion below requires its corresponding typed witness. -/
def Certificate.bindNative (certificate : Certificate requestBytes packetBytes limits) (native : Packet) :
    Except Failure {verified : Certificate requestBytes packetBytes limits // verified.packet = native} :=
  if exactPacket : certificate.packet = native then .ok ⟨certificate, exactPacket⟩
  else .error .nativeMismatch

theorem Certificate.exact_native_discovery (certificate : Certificate requestBytes packetBytes limits)
    (trial : Trial) (pins : JournalPins trial)
    (selected : certificate.selected.discovery = TrialSelection.fromTrial trial)
    (reported : certificate.packet.discovery = TrialProjection.fromTrial trial pins) :
    certificate.packet.discovery.pair.Valid certificate.selected.discovery.registration ∧
      certificate.packet.discovery.attempts = trial.trace.attempts ∧
      (certificate.packet.discovery.axes.map AxisProjection.band) = trial.results.axes.map AxisReport.band := by
  rw [reported, selected]
  exact ⟨trial.trace.matched, rfl, by simp [TrialProjection.fromTrial, AxisProjection.fromReport, List.map_map]⟩

theorem Certificate.conditional_confirmation (certificate : Certificate requestBytes packetBytes limits)
    (meaning : ConditionalMeaning Ω receipt) (pins : JournalPins confirmation)
    (projected : certificate.packet.followUp = some (ConfirmedProjection.fromReceipt receipt pins)) :
    Risk.Bound meaning.journalLaw.law.measure meaning.falseFavorable
      (((certificate.packet.followUp.map ConfirmedProjection.familyRisk).getD 0 : ℚ) : ℝ) ∧
      ((certificate.packet.followUp.map (fun result => result.trial.verdict)).getD .unresolved = .met →
        0 < confirmation.results.primary.band.lower ∧
          ∀ axis ∈ confirmation.results.axes, axis.axis.minimumGain ≤ axis.band.lower) := by
  rw [projected]
  exact ⟨meaning.false_favorable_bounded, fun passed => ⟨confirmation.results.met_has_positive_primary passed,
    confirmation.results.all_required_axes_meet passed⟩⟩

theorem Certificate.exact_eligible_credit (certificate : Certificate requestBytes packetBytes limits)
    (reward : RewardEligibility discovery qualification feedbackPolicy validity) (pins : JournalPins discovery)
    (_trial : certificate.packet.discovery = TrialProjection.fromTrial discovery pins)
    (_validity : certificate.packet.validity = ValidityProjection.fromValidity validity)
    (_reward : certificate.packet.reward = RewardProjection.fromReward reward) :
    qualification discovery ∧
      (∀ key ∈ reward.row.creditInputs reward.campaign.header, key ∉ reward.withdrawn) ∧
      GeoLean.RecordedRun.FixedCampaign.completedRewards reward.campaign.header
          (reward.campaign.rows ++ reward.campaign.rows) reward.withdrawn =
        GeoLean.RecordedRun.FixedCampaign.completedRewards reward.campaign.header reward.campaign.rows reward.withdrawn :=
  ⟨validity.checked, fun _ retained => reward.retained_reward_is_unwithdrawn retained,
    reward.replay_preserves_credit_set⟩

theorem Certificate.exact_authorized_checkpoint (certificate : Certificate requestBytes packetBytes limits)
    (promotion : Promotion reward gain authorize) (earlyPins : JournalPins discovery)
    (latePins : JournalPins confirmation) {scope approval : SourceIndex} {update : CheckpointUpdate}
    (_discovery : certificate.packet.discovery = TrialProjection.fromTrial discovery earlyPins)
    (_confirmation : certificate.packet.followUp = some (ConfirmedProjection.fromReceipt receipt latePins))
    (_validity : certificate.packet.validity = ValidityProjection.fromValidity validity)
    (_reward : certificate.packet.reward = RewardProjection.fromReward reward)
    (reported : certificate.packet.update = .authorized scope approval update)
    (native : certificate.packet.update = UpdateProjection.fromPromotion promotion) :
    (update.previous = discovery.registered.baseline ∧ update.successor = discovery.registered.candidate ∧
      update.rollback = update.previous) ∧ authorize update ∧
      (0 < discovery.results.primary.band.lower ∧ 0 < confirmation.results.primary.band.lower) := by
  have agrees : update = promotion.update := by
    have exactUpdate := reported.symm.trans native
    unfold UpdateProjection.fromPromotion at exactUpdate
    cases exactUpdate
    rfl
  subst update
  exact ⟨promotion.exact_checkpoint_transition, promotion.authorized, gain.positive_in_both_trials⟩

#print axioms Certificate.original_documents
#print axioms Certificate.exact_native_discovery
#print axioms Certificate.conditional_confirmation
#print axioms Certificate.exact_eligible_credit
#print axioms Certificate.exact_authorized_checkpoint

end GeoLean.Statistics.MeasuredGainSource
