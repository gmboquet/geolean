import GeoLean.Statistics.MeasuredGainConfirmation
import GeoLean.RecordedRun.FixedCampaign

/-! Separate validity, reward, measured gain and approved checkpoint transition. -/
namespace GeoLean.Statistics.MeasuredGain

open GeoLean.General (SourceIndex)
open GeoLean.Wire (Limits)
open MeasureTheory

structure FormalValidity (trial : Trial) (qualification : Trial → Prop) where
  original : SourceIndex
  checker : SourceIndex
  claim : SourceIndex
  candidate : SourceIndex
  same_candidate : candidate = trial.registered.candidate
  checked : qualification trial

structure RewardEligibility (trial : Trial) (qualification : Trial → Prop)
    (feedbackPolicy : Trial → SourceIndex → Prop) (validity : FormalValidity trial qualification) where
  approval : SourceIndex
  policy : SourceIndex
  validityOriginal : SourceIndex
  validity_exact : validityOriginal = validity.original
  original : SourceIndex
  originalBytes : List UInt8
  limits : Limits
  campaign : GeoLean.RecordedRun.FixedCampaign.Campaign
  reopened : GeoLean.RecordedRun.FixedCampaign.replay originalBytes limits = some campaign
  protocol_exact : campaign.header.protocol = trial.registered.conditions.protocol.digest
  generation_exact : campaign.header.generation = trial.link.reservation.comparison.generation.digest
  row : GeoLean.RecordedRun.FixedCampaign.Row
  retained : row ∈ campaign.rows
  feedback : SourceIndex
  feedback_exact : row.sample.observation = feedback.digest
  allowed : feedbackPolicy trial feedback
  withdrawn : List String
  eligible : row.outcome.reward ∈
    GeoLean.RecordedRun.FixedCampaign.completedRewards campaign.header campaign.rows withdrawn
  decidedAt : ℕ
  after_row : row.outcome.time ≤ decidedAt

variable {trial : Trial} {qualification : Trial → Prop} {feedbackPolicy : Trial → SourceIndex → Prop}
  {validity : FormalValidity trial qualification}

theorem RewardEligibility.retained_reward_is_unwithdrawn (reward : RewardEligibility trial qualification feedbackPolicy validity)
    {key : String} (source : key ∈ reward.row.creditInputs reward.campaign.header) :
    key ∉ reward.withdrawn := by
  intro removed
  have valid := (GeoLean.RecordedRun.FixedCampaign.replay_sound reward.reopened).2
  exact GeoLean.RecordedRun.FixedCampaign.withdrawn_excludes_credit valid reward.withdrawn reward.retained
    source removed reward.eligible

theorem RewardEligibility.replay_preserves_credit_set (reward : RewardEligibility trial qualification feedbackPolicy validity) :
    GeoLean.RecordedRun.FixedCampaign.completedRewards reward.campaign.header
      (reward.campaign.rows ++ reward.campaign.rows) reward.withdrawn =
      GeoLean.RecordedRun.FixedCampaign.completedRewards reward.campaign.header reward.campaign.rows reward.withdrawn :=
  GeoLean.RecordedRun.FixedCampaign.replay_no_new_credit _ _ _

variable {discovery confirmation : Trial} {Ω : Type} [MeasurableSpace Ω]
variable {receipt : Confirmation discovery confirmation}

structure QualifiedGain (meaning : ConditionalMeaning Ω receipt) where
  discovery_passed : discovery.results.verdict = .met
  independently_confirmed : confirmation.results.verdict = .met

theorem QualifiedGain.positive_in_both_trials {meaning : ConditionalMeaning Ω receipt}
    (gain : QualifiedGain meaning) : 0 < discovery.results.primary.band.lower ∧
      0 < confirmation.results.primary.band.lower :=
  ⟨discovery.results.met_has_positive_primary gain.discovery_passed,
    confirmation.results.met_has_positive_primary gain.independently_confirmed⟩

structure CheckpointUpdate where
  original : SourceIndex
  policy : SourceIndex
  approver : SourceIndex
  activeReceipt : SourceIndex
  previous : SourceIndex
  successor : SourceIndex
  rollback : SourceIndex
  approvedAt : ℕ
  deriving DecidableEq

variable {qualification : Trial → Prop} {feedbackPolicy : Trial → SourceIndex → Prop}
variable {validity : FormalValidity discovery qualification} {meaning : ConditionalMeaning Ω receipt}

/-- Authorization selects one exact active predecessor and one proposed
successor. Applying the update is a separate operational action. -/
structure Promotion (reward : RewardEligibility discovery qualification feedbackPolicy validity)
    (gain : QualifiedGain meaning) (authorize : CheckpointUpdate → Prop) where
  scope : SourceIndex
  approval : SourceIndex
  update : CheckpointUpdate
  authorized : authorize update
  selectedActive : SourceIndex
  active_exact : update.previous = selectedActive
  previous_exact : selectedActive = confirmation.registered.baseline
  successor_exact : update.successor = confirmation.registered.candidate
  rollback_exact : update.rollback = selectedActive
  changed : update.successor ≠ update.previous
  after_reward : reward.decidedAt ≤ update.approvedAt
  after_confirmation : confirmation.pair.baseline.recorded ≤ update.approvedAt ∧
    confirmation.pair.candidate.recorded ≤ update.approvedAt

variable {reward : RewardEligibility discovery qualification feedbackPolicy validity} {gain : QualifiedGain meaning}
  {authorize : CheckpointUpdate → Prop}

theorem Promotion.exact_checkpoint_transition (promotion : Promotion reward gain authorize) :
    promotion.update.previous = discovery.registered.baseline ∧
      promotion.update.successor = discovery.registered.candidate ∧
      promotion.update.rollback = promotion.update.previous := by
  have previous := promotion.active_exact.trans promotion.previous_exact
  have successor := promotion.successor_exact
  exact ⟨previous.trans receipt.same_checkpoints.1.symm, successor.trans receipt.same_checkpoints.2.symm,
    promotion.rollback_exact.trans promotion.active_exact.symm⟩

theorem Promotion.preserves_independent_gain_and_validity (promotion : Promotion reward gain authorize) :
    qualification discovery ∧ discovery.results.verdict = .met ∧ confirmation.results.verdict = .met ∧
      authorize promotion.update ∧ promotion.update.successor ≠ promotion.update.previous :=
  ⟨validity.checked, gain.discovery_passed, gain.independently_confirmed, promotion.authorized, promotion.changed⟩

theorem Promotion.conditional_false_favorable_bound (_promotion : Promotion reward gain authorize) :
    Risk.Bound meaning.journalLaw.law.measure meaning.falseFavorable
      (confirmation.link.journal.report.conditionalFamilyLimit : ℝ) :=
  meaning.false_favorable_bounded

#print axioms RewardEligibility.retained_reward_is_unwithdrawn
#print axioms RewardEligibility.replay_preserves_credit_set
#print axioms QualifiedGain.positive_in_both_trials
#print axioms Promotion.exact_checkpoint_transition
#print axioms Promotion.preserves_independent_gain_and_validity
#print axioms Promotion.conditional_false_favorable_bound

end GeoLean.Statistics.MeasuredGain
