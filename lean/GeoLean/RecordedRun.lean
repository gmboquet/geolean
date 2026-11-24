import GeoLean.TotalProcedure
import GeoLean.RecordedRun.FixedCampaign
import GeoLean.RecordedRun.ConfirmationWords
import GeoLean.Statistics.CheckpointCampaignSource
import GeoLean.Statistics.SharedHistoryCoverage
import Mathlib.Data.Rat.BigOperators

open scoped BigOperators

namespace GeoLean.RecordedRun

/-- A replayed fixed-count projection contains one bound, ordered outcome row for
each scheduled slot. The replay establishes accounting within the declared
recorder scope. Acquisition identity and sampling-law evidence are separate. -/
theorem replay_accounts_for_each_scheduled_slot {original limits campaign}
    (accepted : FixedCampaign.replay original limits = some campaign) {index : Nat}
    (scheduled : index < campaign.header.sampleSize) :
    (∃! row, row ∈ campaign.rows ∧ row.sample.index = index) ∧
      ∀ row ∈ campaign.rows, row.sample.index = index →
        row.Bound campaign.header ∧ row.InOrder campaign.header := by
  have valid := (FixedCampaign.replay_sound accepted).2
  exact ⟨FixedCampaign.declared_slot valid scheduled,
    fun _ present _ => FixedCampaign.bound_and_ordered valid present⟩

open Statistics.SharedHistoryCoverage in
/-- The original acquisition request and statistical publication are checked
against the same procedure pin. The fitted design comes from the original
procedure bytes. The host measures the pin and independently establishes the
acquisition law used to transport the conditional coverage bound. -/
theorem witnessed_coverage_matches_selected_acquisition {pins raw limits result}
    (accepted : replayWitnessedStatistics pins raw limits = .ok result)
    (acquisitionLaw : MeasureTheory.Measure (Words result.fitted.design))
    (sameLaw : acquisitionLaw = law result.fitted.design.params.count)
    (weight : ℝ) (a b : Target → ℝ)
    (posterior : result.fitted.design.posterior.Contains weight)
    (refs : ∀ j, (result.fitted.design.first j).Contains (a j) ∧
      (result.fitted.design.second j).Contains (b j))
    (retain : Words result.fitted.design → Fin result.fitted.design.params.count → Bool) :
    (∃ request execution procedure publication,
      Wire.Grammar.ByteDocument raw.witness.request request ∧
      Wire.Grammar.Admissible limits raw.witness.request request ∧
      ConfirmationWords.decodeRequest pins result.witness.witnessed.campaign request = some () ∧
      Wire.Fields.decodeBytes some raw.execution limits = some execution ∧
      Wire.Fields.decodeBytes some raw.procedure limits = some procedure ∧
      decodeFittedDesign procedure = some result.fitted ∧
      Wire.Grammar.ByteDocument raw.publication publication ∧
      Wire.Grammar.Admissible limits raw.publication publication ∧
      checkPublishedStatistics result.fitted.design result.counts execution pins.procedure
        result.witness publication = some result.published) ∧
    ConfirmationWords.Evidence pins raw.witness limits result.witness ∧
    decodeConfirmationWords result.witness.words = some result.slots.val ∧
    (result.published.coverage : ℝ) ≤ acquisitionLaw.real {words | ∀ j,
      (report result.fitted.design (tally result.fitted.design words (retain words)) j).interval.Contains
        (mix weight (a j) (b j))} := by
  have checked := replayWitnessedStatistics_sound accepted
  obtain ⟨⟨request, requestDocument, requestBound, requestChecked⟩, _, _⟩ :=
    checked.witness.original_documents
  obtain ⟨execution, procedure, _, executionRead, procedureRead, fittedRead, _, _, _, publicationRead⟩ :=
    checked.sources
  obtain ⟨publication, publicationDocument, publicationBound, publicationChecked⟩ :=
    Wire.Fields.decodeBytes_sound publicationRead
  refine ⟨⟨request, execution, procedure, publication, requestDocument, requestBound, requestChecked,
    executionRead, procedureRead, fittedRead, publicationDocument, publicationBound, publicationChecked⟩,
    checked.witness, checked.observed_tally.1, ?_⟩
  rw [sameLaw]
  exact checked.conditional_coverage weight a b posterior refs retain

open Statistics.CheckpointCampaignSource in
/-- Two accepted reports over the same selected checkpoint journal retain the
same reservation identities, dispositions and charged risk. The host owns
selection and authentication of the original journal. -/
theorem checkpoint_replays_preserve_declared_charge {requestBytes firstReport secondReport limits}
    (first : OriginalCertificate requestBytes firstReport limits)
    (second : OriginalCertificate requestBytes secondReport limits) :
    first.selected = second.selected ∧
      first.report.receipts.map (fun row => (row.reservation, row.disposition)) =
        second.report.receipts.map (fun row => (row.reservation, row.disposition)) ∧
      first.report.chargedRisk = second.report.chargedRisk := by
  have sameJournal := Option.some.inj (first.original_request.symm.trans second.original_request)
  refine ⟨sameJournal, ?_, ?_⟩
  · rw [first.exact_receipts, second.exact_receipts, sameJournal]
  · rw [first.exact_charge, second.exact_charge, sameJournal]

section CheckpointResume

open Statistics.CheckpointCampaignSource

inductive CheckpointResumptionFailure where
  | originalReport (reason : Failure)
  | resumedReport (reason : Failure)
  | changedReport
  deriving DecidableEq

/-- An unchanged accounting replay of an already selected journal. -/
structure CheckpointResumption (request originalReport resumedReport : List UInt8) (limits : Wire.Limits) where
  before : OriginalCertificate request originalReport limits
  after : OriginalCertificate request resumedReport limits
  sameReport : before.report = after.report

/-- Reopen both reports against the same original request and require the
same ordered receipts and issuance before reusing prior accounting. -/
def replayCheckpointResumption (request originalReport resumedReport : List UInt8) (limits : Wire.Limits) :
    Except CheckpointResumptionFailure (CheckpointResumption request originalReport resumedReport limits) := do
  let before ← (replay request originalReport limits).mapError .originalReport
  let after ← (replay request resumedReport limits).mapError .resumedReport
  if same : before.report = after.report then
    return ⟨before, after, same⟩
  throw .changedReport

theorem CheckpointResumption.preserves_accounting {request originalReport resumedReport limits}
    (resumption : CheckpointResumption request originalReport resumedReport limits) :
    resumption.before.selected = resumption.after.selected ∧
    resumption.before.report.receipts = resumption.after.report.receipts ∧
    resumption.before.report.issued = resumption.after.report.issued ∧
    resumption.before.report.chargedRisk = resumption.after.report.chargedRisk ∧
    resumption.before.report.conditionalFamilyLimit = resumption.after.report.conditionalFamilyLimit := by
  refine ⟨(checkpoint_replays_preserve_declared_charge resumption.before resumption.after).1, ?_⟩
  rw [resumption.sameReport]
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms CheckpointResumption.preserves_accounting

end CheckpointResume

open FixedCampaign in
/-- A protected original campaign keeps its registered partition and exposure
scope. Repeating its decoded rows adds no sample or reward identity, and
withdrawal still applies to the same registered sources. -/
theorem protected_campaign_replay_retains_declared_credit {original limits campaign}
    (accepted : replayProtected original limits = .ok campaign) (withdrawn : List String) :
    ([campaign.header.fit, campaign.header.calibration, campaign.header.confirmation] : List String).Nodup ∧
    ((∃ first ∈ campaign.rows, first.outcome.lineageSequence = campaign.header.firstFeedback) ∧
      ∀ exposed ∈ campaign.rows, ∀ feedback ∈ campaign.rows,
        exposed.exposure.sequence < feedback.outcome.lineageSequence) ∧
    recordedSamples (campaign.rows ++ campaign.rows) = recordedSamples campaign.rows ∧
    completedRewards campaign.header (campaign.rows ++ campaign.rows) withdrawn =
      completedRewards campaign.header campaign.rows withdrawn ∧
    (∀ row ∈ campaign.rows, row.outcome.status ≠ .completed →
      row.outcome.reward ∉ completedRewards campaign.header (campaign.rows ++ campaign.rows) withdrawn) ∧
    ∀ row ∈ campaign.rows, ∀ key ∈ row.creditInputs campaign.header, key ∈ withdrawn →
      row.outcome.reward ∉ completedRewards campaign.header (campaign.rows ++ campaign.rows) withdrawn := by
  have valid := (replay_sound (replayProtected_sound accepted).1).2
  refine ⟨valid.2.1, protected_feedback_follows_every_exposure accepted,
    replay_no_new_samples _, replay_no_new_credit _ _ _, ?_, ?_⟩
  · intro row present incomplete
    rw [replay_no_new_credit]
    exact noncompleted_excludes_credit valid withdrawn present incomplete
  · intro row present key input removed
    rw [replay_no_new_credit]
    exact withdrawn_excludes_credit valid withdrawn present input removed

section CrossPilotCredit

open FixedCampaign

def declaredPilotSources (row : Row) : List String :=
  row.sample.observation :: row.exposure.source :: row.exposure.parents

/-- Credit from a protected pilot campaign keeps the existing completion and
withdrawal checks. The host supplies the protected source identities and
their ancestral closure across the selected pilots. -/
def protectedPilotRewards (campaign : Campaign) (protectedSources withdrawn : List String) : Finset String :=
  let eligible := campaign.rows.filter fun row =>
    decide (row.sample.partition ≠ .confirmation) &&
      (declaredPilotSources row).all (fun key => !protectedSources.contains key)
  completedRewards campaign.header eligible withdrawn

theorem protected_pilot_campaign_excludes_confirmation_credit {original limits campaign}
    (accepted : replayProtected original limits = .ok campaign) (protectedSources withdrawn : List String)
    {row : Row} (present : row ∈ campaign.rows)
    (blocked : row.sample.partition = .confirmation ∨
      ∃ key, key ∈ declaredPilotSources row ∧ key ∈ protectedSources) :
    row.outcome.reward ∉ protectedPilotRewards campaign protectedSources withdrawn := by
  have valid := (replay_sound (replayProtected_sound accepted).1).2
  simp only [protectedPilotRewards, completedRewards, List.mem_toFinset, List.mem_map, List.mem_filter]
  rintro ⟨other, ⟨⟨otherPresent, eligible⟩, _⟩, same⟩
  cases exact_reward_identity valid otherPresent present same
  obtain ⟨notConfirmation, allowed⟩ := Bool.and_eq_true_iff.mp eligible
  rcases blocked with confirmation | ⟨key, declared, selected⟩
  · exact (of_decide_eq_true notConfirmation) confirmation
  · have absent : key ∉ protectedSources := by
      simpa using List.all_eq_true.mp allowed key declared
    exact absent selected

#print axioms protected_pilot_campaign_excludes_confirmation_credit

end CrossPilotCredit

/-- Exact data retained for a mathematical report. Process chronology and origin
    are separate attestations, not fields that confer mathematical authority. -/
structure Entry where
  input : ℚ
  bit : Bool
  candidate : ℚ
  error : ℚ
  fallback : Bool
  lower : ℚ
  upper : ℚ

def Valid (q : ℝ) (a b numerical : ℚ) (entry : Entry) : Prop :=
  entry.input = cond entry.bit 1 0 ∧
  entry.lower = (if entry.fallback then a else max a (entry.candidate-entry.error)) ∧
  entry.upper = (if entry.fallback then b else min b (entry.candidate+entry.error)) ∧
  (entry.fallback = false → 0 ≤ (entry.error:ℝ) ∧ (entry.error:ℝ) ≤ (numerical:ℝ) ∧
    |GeoLean.Bernoulli.output q entry.bit-(entry.candidate:ℝ)| ≤ (entry.error:ℝ))

structure Block where
  count : ℕ
  entry : Entry

abbrev Index {k : ℕ} (blocks : Fin k → Block) := (j : Fin k) × Fin (blocks j).count

def entryAt {k : ℕ} (blocks : Fin k → Block) (i : Index blocks) : Entry :=
  (blocks i.1).entry

/-- A bijection retains every multiplicity. Weighted reporting is independent of
    the chosen enumeration, rather than silently discarding failed observations. -/
noncomputable def ordering {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) : Index blocks ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma,Fintype.card_fin] using count)

noncomputable def atSlot {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (i : Fin n) : Entry :=
  entryAt blocks ((ordering blocks count).symm i)

noncomputable def observed {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (i : Fin n) : Bool :=
  (atSlot blocks count i).bit

/-- All unobserved data vectors get full-support fallback. The observed record
    carries actual checked per-draw bounds; no fixed-target membership is asserted. -/
noncomputable def trace {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (q : ℝ) (a b numerical : ℚ)
    (valid : ∀ j, Valid q a b numerical (blocks j).entry) :
    GeoLean.Procedure.Trace n q (numerical:ℝ) := by
  classical
  exact {
    candidate := fun i ω ↦ if ω=observed blocks count then ((atSlot blocks count i).candidate:ℝ) else 0
    error := fun i ω ↦ if ω=observed blocks count then ((atSlot blocks count i).error:ℝ) else 0
    fallback := fun i ω ↦ if ω=observed blocks count then (atSlot blocks count i).fallback else true
    valid := by
      intro i ω h
      split_ifs at h with same
      · subst ω
        have property := (valid ((ordering blocks count).symm i).1).2.2.2 h
        simpa only [ite_true,GeoLean.Bernoulli.sample,observed] using property
  }

lemma lower_observed {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (q : ℝ) (a b numerical : ℚ)
    (valid : ∀ j, Valid q a b numerical (blocks j).entry) (i : Fin n) :
    GeoLean.Procedure.lower (trace blocks count q a b numerical valid) (a:ℝ) i
      (observed blocks count) = ((atSlot blocks count i).lower:ℝ) := by
  classical
  have bounds := (valid ((ordering blocks count).symm i).1).2.1
  change (atSlot blocks count i).lower = (if (atSlot blocks count i).fallback then a
    else max a ((atSlot blocks count i).candidate-(atSlot blocks count i).error)) at bounds
  simp only [GeoLean.Procedure.lower,trace,ite_true]
  rw [bounds]
  cases h : (atSlot blocks count i).fallback <;>
    simp [Rat.cast_max,Rat.cast_sub]

lemma upper_observed {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (q : ℝ) (a b numerical : ℚ)
    (valid : ∀ j, Valid q a b numerical (blocks j).entry) (i : Fin n) :
    GeoLean.Procedure.upper (trace blocks count q a b numerical valid) (b:ℝ) i
      (observed blocks count) = ((atSlot blocks count i).upper:ℝ) := by
  classical
  have bounds := (valid ((ordering blocks count).symm i).1).2.2.1
  change (atSlot blocks count i).upper = (if (atSlot blocks count i).fallback then b
    else min b ((atSlot blocks count i).candidate+(atSlot blocks count i).error)) at bounds
  simp only [GeoLean.Procedure.upper,trace,ite_true]
  rw [bounds]
  cases h : (atSlot blocks count i).fallback <;>
    simp [Rat.cast_min,Rat.cast_add]

lemma sum_reindex {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (f : Entry → ℝ) :
    (∑ i : Fin n, f (atSlot blocks count i)) =
      ∑ j : Fin k, ((blocks j).count:ℝ)*f (blocks j).entry := by
  have reindex := ((ordering blocks count).symm).sum_comp (fun x ↦ f (entryAt blocks x))
  change (∑ i, (fun x ↦ f (entryAt blocks x)) ((ordering blocks count).symm i)) = _
  rw [reindex,Fintype.sum_sigma]
  simp only [entryAt,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The realized interval is exactly the total procedure's interval on all retained
    entries, with block multiplicities checked and no posterior/certainty coercion. -/
theorem report_interval {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (q : ℝ) (a b numerical radius : ℚ)
    (valid : ∀ j, Valid q a b numerical (blocks j).entry) :
    GeoLean.Procedure.intervalLower (trace blocks count q a b numerical valid) a radius
      (observed blocks count) =
        ((∑ j : Fin k, ((blocks j).count:ℚ)*(blocks j).entry.lower)/(n:ℚ)-radius:ℚ) ∧
    GeoLean.Procedure.intervalUpper (trace blocks count q a b numerical valid) b radius
      (observed blocks count) =
        ((∑ j : Fin k, ((blocks j).count:ℚ)*(blocks j).entry.upper)/(n:ℚ)+radius:ℚ) := by
  constructor
  · unfold GeoLean.Procedure.intervalLower
    simp_rw [lower_observed]
    rw [sum_reindex blocks count (fun e ↦ (e.lower:ℝ))]
    simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]
  · unfold GeoLean.Procedure.intervalUpper
    simp_rw [upper_observed]
    rw [sum_reindex blocks count (fun e ↦ (e.upper:ℝ))]
    simp only [Rat.cast_add,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]

end GeoLean.RecordedRun
