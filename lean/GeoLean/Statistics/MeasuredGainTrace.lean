import GeoLean.Statistics.MeasuredGain
import GeoLean.Statistics.CheckpointCampaignSource

/-! Exact original checkpoint comparison and retained whole-block arm outcomes. -/
namespace GeoLean.Statistics.MeasuredGain

open GeoLean.General (SourceIndex)
open GeoLean.Wire (Limits)

structure ReservationLink (registered : Registration) where
  requestBytes : List UInt8
  reportBytes : List UInt8
  limits : Limits
  journal : CheckpointCampaignSource.OriginalCertificate requestBytes reportBytes limits
  campaign : CheckpointCampaign.Campaign
  reservation : CheckpointCampaign.Reservation
  terminal : CheckpointCampaignSource.Receipt
  enrolled : campaign ∈ journal.selected.campaigns
  reserved : reservation ∈ campaign.reservations
  terminal_recorded : terminal ∈ journal.report.receipts
  terminal_selected : terminal.reservation = reservation.original
  terminal_completed : terminal.disposition = .completed
  completed : reservation.disposition = .completed
  campaign_exact : campaign.original = registered.campaign
  comparison_exact : reservation.comparison.original = registered.comparison
  checkpoints_exact : reservation.comparison.baselineCheckpoint = registered.baseline ∧
    reservation.comparison.candidateCheckpoint = registered.candidate
  protocol_exact : campaign.protocol = registered.conditions.protocol
  task_exact : reservation.comparison.taskFamily = registered.conditions.taskFamily
  metric_exact : reservation.comparison.evaluationRule = registered.conditions.metric
  cases_exact : reservation.blocks = registered.conditions.cases
  frozen_exact : reservation.frozenAt = registered.frozenAt
  exposure : ℕ
  exposure_exact : reservation.firstExposure = some exposure

theorem ReservationLink.exposure_after_frozen_reservation {registered : Registration}
    (link : ReservationLink registered) :
    registered.frozenAt < link.reservation.reservedAt ∧ link.reservation.reservedAt < link.exposure := by
  rw [← link.frozen_exact]
  exact CheckpointCampaign.Declaration.exposure_is_after_reservation link.journal.valid link.enrolled link.reserved
    link.exposure_exact

def Pair.observation (pair : Pair) : Arm → Observation
  | .baseline => pair.baseline
  | .candidate => pair.candidate

structure BlockCapture where
  original : SourceIndex
  armObservation : SourceIndex
  opened : ℕ
  available : ℕ
  observations : List SourceIndex
  deriving DecidableEq

def BlockCapture.Valid (capture : BlockCapture) (arm : Observation) (block : CheckpointCampaign.Block)
    (exposure : ℕ) : Prop :=
  capture.armObservation = arm.original ∧ arm.started ≤ capture.opened ∧ exposure ≤ capture.opened ∧
    capture.opened ≤ capture.available ∧ capture.available ≤ arm.recorded ∧ capture.observations.Nodup ∧
    ∀ original ∈ capture.observations, original ∈ block.observations ∧ original ∈ arm.readInputs

instance (capture : BlockCapture) (arm : Observation) (block : CheckpointCampaign.Block) (exposure : ℕ) :
    Decidable (capture.Valid arm block exposure) := by
  unfold BlockCapture.Valid
  infer_instance

inductive ArmAttempt where
  | completed (capture : BlockCapture) (result : SourceIndex)
  | failed (capture : BlockCapture) (diagnostic : SourceIndex)
  | interrupted (capture : BlockCapture) (record : SourceIndex)
  | unlaunched (reason : SourceIndex)
  deriving DecidableEq

def ArmAttempt.capture : ArmAttempt → Option BlockCapture
  | .completed capture _ | .failed capture _ | .interrupted capture _ => some capture
  | .unlaunched _ => none

def ArmAttempt.Whole (attempt : ArmAttempt) (block : CheckpointCampaign.Block) : Prop :=
  match attempt with
  | .completed capture _ => capture.observations = block.observations
  | _ => True

instance (attempt : ArmAttempt) (block : CheckpointCampaign.Block) : Decidable (attempt.Whole block) := by
  unfold ArmAttempt.Whole
  split <;> infer_instance

def ArmAttempt.Valid (attempt : ArmAttempt) (arm : Observation) (block : CheckpointCampaign.Block) (exposure : ℕ) :
    Prop :=
  attempt.Whole block ∧ ∀ capture ∈ attempt.capture.toList, capture.Valid arm block exposure

instance (attempt : ArmAttempt) (arm : Observation) (block : CheckpointCampaign.Block) (exposure : ℕ) :
    Decidable (attempt.Valid arm block exposure) := by
  unfold ArmAttempt.Valid
  infer_instance

structure BlockAttempt where
  original : SourceIndex
  block : CheckpointCampaign.Block
  baseline : ArmAttempt
  candidate : ArmAttempt
  deriving DecidableEq

def BlockAttempt.onArm (attempt : BlockAttempt) : Arm → ArmAttempt
  | .baseline => attempt.baseline
  | .candidate => attempt.candidate

structure CompleteTrace {registered : Registration} (pair : Pair) (link : ReservationLink registered) where
  original : SourceIndex
  matches_terminal : original = link.terminal.outcomeOriginal
  matched : pair.Valid registered
  attempts : List BlockAttempt
  exact_roster : attempts.map (fun row => row.block.original) = link.reservation.blocks
  unique_attempts : (attempts.map BlockAttempt.original).Nodup
  exact_blocks : ∀ row ∈ attempts, row.block ∈ link.journal.selected.roster.protectedBlocks
  baseline_matched : ∀ row ∈ attempts, row.baseline.Valid pair.baseline row.block link.exposure
  candidate_matched : ∀ row ∈ attempts, row.candidate.Valid pair.candidate row.block link.exposure

variable {registered : Registration} {pair : Pair} {link : ReservationLink registered}

theorem CompleteTrace.exact_cases (trace : CompleteTrace pair link) :
    trace.attempts.map (fun row => row.block.original) = registered.conditions.cases := by
  rw [trace.exact_roster, link.cases_exact]

theorem CompleteTrace.arm_selection (trace : CompleteTrace pair link) {row : BlockAttempt}
    (kept : row ∈ trace.attempts) (arm : Arm) :
    (row.onArm arm).Valid (pair.observation arm) row.block link.exposure := by
  cases arm with
  | baseline => exact trace.baseline_matched row kept
  | candidate => exact trace.candidate_matched row kept

theorem CompleteTrace.completed_preserves_whole_block (trace : CompleteTrace pair link) {row : BlockAttempt}
    (kept : row ∈ trace.attempts) (arm : Arm) {capture : BlockCapture} {result : SourceIndex}
    (completed : row.onArm arm = .completed capture result) :
    capture.observations = row.block.observations := by
  have whole := (trace.arm_selection kept arm).1
  rw [completed] at whole
  exact whole

theorem CompleteTrace.captured_original_is_protected (trace : CompleteTrace pair link) {row : BlockAttempt}
    (kept : row ∈ trace.attempts) (arm : Arm) {capture : BlockCapture}
    (opened : (row.onArm arm).capture = some capture) {original : SourceIndex}
    (present : original ∈ capture.observations) :
    original ∈ row.block.observations ∧ original ∈ (pair.observation arm).readInputs ∧
      original ∉ link.journal.selected.roster.development := by
  have captureScope := (trace.arm_selection kept arm).2 capture (by simp [opened])
  rcases captureScope with ⟨_, _, _, _, _, _, exactInputs⟩
  have parts := exactInputs original present
  have isProtected : original ∈ link.journal.selected.roster.protectedObservations :=
    List.mem_flatMap.mpr ⟨row.block, trace.exact_blocks row kept, parts.1⟩
  exact ⟨parts.1, parts.2, fun development =>
    CheckpointCampaign.Roster.no_development_overlap link.journal.valid.1 development isProtected⟩

theorem CompleteTrace.captured_open_follows_reservation (trace : CompleteTrace pair link) {row : BlockAttempt}
    (kept : row ∈ trace.attempts) (arm : Arm) {capture : BlockCapture} (opened : (row.onArm arm).capture = some capture) :
    link.reservation.reservedAt < capture.opened := by
  have chronology := (trace.arm_selection kept arm).2 capture (by simp [opened])
  exact link.exposure_after_frozen_reservation.2.trans_le chronology.2.2.1

#print axioms ReservationLink.exposure_after_frozen_reservation
#print axioms CompleteTrace.exact_cases
#print axioms CompleteTrace.completed_preserves_whole_block
#print axioms CompleteTrace.captured_original_is_protected
#print axioms CompleteTrace.captured_open_follows_reservation

end GeoLean.Statistics.MeasuredGain
