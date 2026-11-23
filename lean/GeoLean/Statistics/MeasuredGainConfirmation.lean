import GeoLean.Statistics.MeasuredGainBounds

/-! Protected independent confirmation and same-history probability evidence. -/
namespace GeoLean.Statistics.MeasuredGain

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.CheckpointCampaign (Interpretation IssuedComparison)
open MeasureTheory

structure Trial where
  registered : Registration
  pair : Pair
  link : ReservationLink registered
  trace : CompleteTrace pair link
  plan : ScorePlan registered
  results : Results plan trace

def Trial.protectedInputs (trial : Trial) : List SourceIndex :=
  trial.trace.attempts.flatMap (fun attempt => attempt.block.observations)

def Trial.dependenceUnits (trial : Trial) : List SourceIndex :=
  trial.trace.attempts.map (fun attempt => attempt.block.dependence)

def Trial.physicalSupports (trial : Trial) : List CheckpointCampaign.PhysicalSupport :=
  trial.trace.attempts.map (fun attempt => attempt.block.support)

def Trial.records (trial : Trial) : List SourceIndex :=
  trial.pair.baseline.readInputs ++ trial.pair.candidate.readInputs

inductive SamplingPolicy where
  | fixed (original : SourceIndex) (blocks : ℕ)
  | registered (original filtration : SourceIndex)
  deriving DecidableEq

def SamplingPolicy.Matches (policy : SamplingPolicy) (trial : Trial) : Prop :=
  match policy with
  | .fixed original blocks => original = trial.link.journal.selected.selectionRule ∧
      0 < blocks ∧ blocks = trial.trace.attempts.length
  | .registered original _ => original = trial.link.journal.selected.selectionRule

instance (policy : SamplingPolicy) (trial : Trial) : Decidable (policy.Matches trial) := by
  unfold SamplingPolicy.Matches
  split <;> infer_instance

structure Confirmation (discovery confirmation : Trial) where
  approval : SourceIndex
  reviewer : SourceIndex
  reviewer_separate_baseline : reviewer ≠ discovery.pair.baseline.observer
  reviewer_separate_candidate : reviewer ≠ discovery.pair.candidate.observer
  discoveryReleasedAt : ℕ
  discovery_recorded : discovery.pair.baseline.recorded ≤ discoveryReleasedAt ∧
    discovery.pair.candidate.recorded ≤ discoveryReleasedAt
  release_before_confirmation : discoveryReleasedAt < confirmation.link.exposure
  same_checkpoints : discovery.registered.baseline = confirmation.registered.baseline ∧
    discovery.registered.candidate = confirmation.registered.candidate
  same_protocol : discovery.registered.conditions.protocol = confirmation.registered.conditions.protocol
  same_evaluator : discovery.registered.conditions.evaluator = confirmation.registered.conditions.evaluator
  same_metric : discovery.registered.conditions.metric = confirmation.registered.conditions.metric
  same_task_family : discovery.registered.conditions.taskFamily = confirmation.registered.conditions.taskFamily
  same_primary : discovery.plan.primary = confirmation.plan.primary
  same_regressions : discovery.plan.regressions = confirmation.plan.regressions
  same_platform : discovery.registered.conditions.platform = confirmation.registered.conditions.platform
  same_resource_method : discovery.registered.conditions.resourceMethod = confirmation.registered.conditions.resourceMethod
  same_budget : discovery.registered.conditions.ceiling = confirmation.registered.conditions.ceiling
  independent_physical_roles : discovery.dependenceUnits.Disjoint confirmation.dependenceUnits
  distinct_physical_support : discovery.physicalSupports.Disjoint confirmation.physicalSupports
  held_out_again : discovery.protectedInputs.Disjoint confirmation.protectedInputs
  earlier_reads_excluded : discovery.records.Disjoint confirmation.protectedInputs
  excluded_from_earlier_development :
    discovery.link.journal.selected.roster.development.Disjoint confirmation.protectedInputs
  policy : SamplingPolicy
  sampling_matches : policy.Matches confirmation
  issued_exact : confirmation.link.journal.report.issued = some confirmation.link.reservation.original

theorem Confirmation.fresh_inputs {discovery confirmation : Trial} (receipt : Confirmation discovery confirmation)
    {original : SourceIndex} (protectedInput : original ∈ confirmation.protectedInputs) :
    original ∉ discovery.protectedInputs ∧ original ∉ discovery.records ∧
      original ∉ discovery.link.journal.selected.roster.development :=
  ⟨fun reused => receipt.held_out_again reused protectedInput,
    fun reused => receipt.earlier_reads_excluded reused protectedInput,
    fun reused => receipt.excluded_from_earlier_development reused protectedInput⟩

theorem Confirmation.disjoint_physical_blocks {discovery confirmation : Trial}
    (receipt : Confirmation discovery confirmation) {unit : SourceIndex}
    (enrolled : unit ∈ confirmation.dependenceUnits) : unit ∉ discovery.dependenceUnits :=
  fun reused => receipt.independent_physical_roles reused enrolled

variable {discovery confirmation : Trial} {Ω : Type} [MeasurableSpace Ω]

/-- Both modes keep the exact original rule. Adaptive issuance additionally
requires a genuine stopping time in the selected journal's history. -/
inductive SamplingMeaning (meaning : Interpretation Ω confirmation.link.journal.selected)
    (select : Ω → Option (IssuedComparison confirmation.link.journal.selected)) : SamplingPolicy → Type
  | fixed (original : SourceIndex) (blocks : ℕ)
      (chosen : IssuedComparison confirmation.link.journal.selected)
      (fixedChoice : ∀ world, select world = none ∨ select world = some chosen) :
      SamplingMeaning meaning select (.fixed original blocks)
  | registered (original filtration : SourceIndex) (stop : Ω → ℕ)
      (lawful : IsStoppingTime meaning.history stop)
      (exactOrdinal : ∀ world chosen, select world = some chosen → chosen.2.val = stop world) :
      SamplingMeaning meaning select (.registered original filtration)

structure ConditionalMeaning (Ω : Type) [MeasurableSpace Ω] (receipt : Confirmation discovery confirmation) where
  journalLaw : Interpretation Ω confirmation.link.journal.selected
  select : Ω → Option (IssuedComparison confirmation.link.journal.selected)
  rule : SamplingMeaning journalLaw select receipt.policy
  world : Ω
  chosen : IssuedComparison confirmation.link.journal.selected
  observed_selection : select world = some chosen
  selected_campaign : confirmation.link.journal.selected.campaignAt chosen.1 = confirmation.link.campaign
  selected_reservation : (confirmation.link.journal.selected.campaignAt chosen.1).atOrdinal chosen.2 =
    confirmation.link.reservation
  favorable : Ω → Prop
  exact_observed_verdict : favorable world ↔ confirmation.results.verdict = .met
  trueGain : Axis → Ω → ℝ
  honest_fallback : ∀ world, favorable world →
    (∃ axis ∈ confirmation.results.axes, trueGain axis.axis world < (axis.axis.minimumGain : ℝ)) →
    ∃ issued, select world = some issued ∧ world ∈ journalLaw.ordinalFailure issued.1 issued.2.val

def ConditionalMeaning.falseFavorable {receipt : Confirmation discovery confirmation}
    (meaning : ConditionalMeaning Ω receipt) : Set Ω :=
  {world | meaning.favorable world ∧
    ∃ axis ∈ confirmation.results.axes, meaning.trueGain axis.axis world < (axis.axis.minimumGain : ℝ)}

theorem ConditionalMeaning.false_favorable_bounded {receipt : Confirmation discovery confirmation}
    (meaning : ConditionalMeaning Ω receipt) :
    Risk.Bound meaning.journalLaw.law.measure meaning.falseFavorable
      (confirmation.link.journal.report.conditionalFamilyLimit : ℝ) := by
  letI := meaning.journalLaw.law.isProbability
  have within : meaning.falseFavorable ⊆
      {world | ∃ issued, meaning.select world = some issued ∧
        world ∈ meaning.journalLaw.ordinalFailure issued.1 issued.2.val} := by
    intro world wrong
    exact meaning.honest_fallback world wrong.1 wrong.2
  exact ⟨(measureReal_mono within).trans
    (confirmation.link.journal.conditional_issued_bound meaning.journalLaw meaning.select)⟩

theorem ConditionalMeaning.observed_result_has_all_required_axes {receipt : Confirmation discovery confirmation}
    (meaning : ConditionalMeaning Ω receipt) (favorable : meaning.favorable meaning.world) :
    0 < confirmation.results.primary.band.lower ∧
      ∀ report ∈ confirmation.results.axes, report.axis.minimumGain ≤ report.band.lower := by
  have met := meaning.exact_observed_verdict.mp favorable
  exact ⟨confirmation.results.met_has_positive_primary met, confirmation.results.all_required_axes_meet met⟩

#print axioms Confirmation.fresh_inputs
#print axioms Confirmation.disjoint_physical_blocks
#print axioms ConditionalMeaning.false_favorable_bounded
#print axioms ConditionalMeaning.observed_result_has_all_required_axes

end GeoLean.Statistics.MeasuredGain
