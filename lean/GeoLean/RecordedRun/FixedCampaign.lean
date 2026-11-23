import GeoLean.Wire.Fields
import Mathlib.Data.Finset.Lattice.Lemmas

/-! Check the typed projection of a fixed-count campaign's frozen declaration
and measured ledger. The SQLite reader and hash checks are host premises.
Sequence and declared times establish consistency inside the supplied record. -/
namespace GeoLean.RecordedRun.FixedCampaign

open GeoLean.Wire GeoLean.Wire.Fields

inductive Partition where
  | fit | calibration | confirmation
  deriving DecidableEq

inductive Status where
  | completed | failed | aborted
  deriving DecidableEq

structure Header where
  protocol : String
  generation : String
  fit : String
  calibration : String
  confirmation : String
  sampleSize : Nat
  activatedGeneration : Nat
  frozenProtocol : Nat
  activatedCampaign : Nat
  firstFeedback : Nat
  sealed : Nat

structure Sample where
  index : Nat
  specimen : String
  observation : String
  partition : Partition

structure Run where
  identity : String
  id : String
  protocol : String
  generation : String
  index : Nat
  specimen : String
  sequence : Nat
  time : Nat

structure Exposure where
  identity : String
  run : String
  event : String
  generation : String
  source : String
  parents : List String
  lineageSequence : Nat
  sequence : Nat
  time : Nat

structure Outcome where
  identity : String
  run : String
  exposure : String
  reward : String
  status : Status
  lineageSequence : Nat
  sequence : Nat
  time : Nat

structure Row where
  sample : Sample
  run : Run
  exposure : Exposure
  outcome : Outcome

def Row.Bound (header : Header) (row : Row) : Prop :=
  row.run.protocol = header.protocol ∧ row.run.generation = header.generation ∧
  row.run.index = row.sample.index ∧ row.run.specimen = row.sample.specimen ∧
  row.exposure.run = row.run.identity ∧ row.exposure.event = row.run.id ∧
  row.exposure.generation = header.generation ∧ row.exposure.source = row.sample.observation ∧
  row.exposure.parents = [] ∧ row.outcome.run = row.run.identity ∧
  row.outcome.exposure = row.exposure.identity

def Row.InOrder (header : Header) (row : Row) : Prop :=
  header.activatedCampaign < row.run.sequence ∧ row.run.sequence < header.firstFeedback ∧
  header.firstFeedback ≤ row.outcome.lineageSequence ∧
  row.run.sequence < row.exposure.lineageSequence ∧
  row.exposure.lineageSequence < row.exposure.sequence ∧
  row.exposure.sequence < row.outcome.lineageSequence ∧
  row.outcome.lineageSequence < row.outcome.sequence ∧ row.outcome.sequence < header.sealed ∧
  row.run.time ≤ row.exposure.time ∧ row.exposure.time ≤ row.outcome.time

instance (header : Header) (row : Row) : Decidable (row.Bound header ∧ row.InOrder header) := by
  unfold Row.Bound Row.InOrder
  infer_instance

def Row.auditSlots (row : Row) : List Nat :=
  [row.run.sequence, row.exposure.lineageSequence, row.exposure.sequence,
    row.outcome.lineageSequence, row.outcome.sequence]

structure Campaign where
  header : Header
  rows : List Row

def Campaign.auditSlots (campaign : Campaign) : List Nat :=
  let header := campaign.header
  [header.activatedGeneration, header.frozenProtocol, header.activatedCampaign, header.sealed] ++
    campaign.rows.flatMap Row.auditSlots

def Campaign.indices (campaign : Campaign) : List Nat := campaign.rows.map fun row => row.sample.index

def Campaign.count (campaign : Campaign) (partition : Partition) : Nat :=
  campaign.rows.countP fun row => row.sample.partition = partition

def Campaign.ValidWithAudit (campaign : Campaign) (extra : List Nat) : Prop :=
  let header := campaign.header
  let rows := campaign.rows
  (header.activatedGeneration < header.frozenProtocol ∧ header.frozenProtocol < header.activatedCampaign) ∧
  ([header.fit, header.calibration, header.confirmation] : List String).Nodup ∧
  (0 < campaign.count .fit ∧ 0 < campaign.count .calibration ∧ 0 < campaign.count .confirmation) ∧
  campaign.indices = List.range header.sampleSize ∧
  (extra ++ campaign.auditSlots).Perm (List.range (5 * header.sampleSize + 4 + extra.length)) ∧
  (rows.map (fun row => row.sample.specimen)).Nodup ∧
  (rows.map (fun row => row.sample.observation)).Nodup ∧
  (rows.map (fun row => row.run.identity)).Nodup ∧ (rows.map (fun row => row.run.id)).Nodup ∧
  (rows.map (fun row => row.exposure.identity)).Nodup ∧ (rows.map (fun row => row.outcome.identity)).Nodup ∧
  (rows.map (fun row => row.outcome.reward)).Nodup ∧
  rows.all (fun row => decide (row.Bound header ∧ row.InOrder header)) = true

instance (campaign : Campaign) (extra : List Nat) : Decidable (campaign.ValidWithAudit extra) := by
  unfold Campaign.ValidWithAudit
  infer_instance

def Campaign.Valid (campaign : Campaign) : Prop := campaign.ValidWithAudit []

instance (campaign : Campaign) : Decidable campaign.Valid := by
  unfold Campaign.Valid
  infer_instance

theorem declared_slot {campaign : Campaign} (valid : campaign.Valid)
    {index : Nat} (within : index < campaign.header.sampleSize) :
    ∃! row, row ∈ campaign.rows ∧ row.sample.index = index := by
  obtain ⟨_, _, _, indices, _⟩ := valid
  have covered : index ∈ campaign.indices := by rw [indices]; exact List.mem_range.mpr within
  have unique : campaign.indices.Nodup := by rw [indices]; exact List.nodup_range
  obtain ⟨row, present, same⟩ := List.mem_map.mp covered
  refine ⟨row, ⟨present, same⟩, ?_⟩
  intro other ⟨found, eq⟩
  exact List.inj_on_of_nodup_map unique found present (eq.trans same.symm)

theorem audit_slots_complete {campaign : Campaign} (valid : campaign.Valid) :
    campaign.auditSlots.Perm (List.range (5 * campaign.header.sampleSize + 4)) := by
  obtain ⟨_, _, _, _, slots, _⟩ := valid
  exact slots

theorem bound_and_ordered {campaign : Campaign} {extra} (valid : campaign.ValidWithAudit extra) {row : Row}
    (present : row ∈ campaign.rows) : row.Bound campaign.header ∧ row.InOrder campaign.header := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rows⟩ := valid
  exact of_decide_eq_true (List.all_eq_true.mp rows row present)

theorem exact_reward_identity {campaign : Campaign} (valid : campaign.Valid) {a b : Row}
    (left : a ∈ campaign.rows) (right : b ∈ campaign.rows) (same : a.outcome.reward = b.outcome.reward) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rewards, _⟩ := valid
  exact List.inj_on_of_nodup_map rewards left right same

def recordedSamples (rows : List Row) : Finset String :=
  (rows.map fun row => row.sample.observation).toFinset

theorem replay_no_new_samples (rows : List Row) :
    recordedSamples (rows ++ rows) = recordedSamples rows := by
  simp [recordedSamples, List.toFinset_append]

def Header.partitionIdentity (header : Header) : Partition → String
  | .fit => header.fit
  | .calibration => header.calibration
  | .confirmation => header.confirmation

def Row.creditInputs (header : Header) (row : Row) : List String :=
  [header.protocol, header.generation, header.partitionIdentity row.sample.partition, row.sample.observation,
    row.run.identity, row.exposure.identity, row.outcome.identity, row.outcome.reward]

/-- The set of retained completed reward identities still available under the
supplied withdrawal list. This grants no scientific or training authority. -/
def completedRewards (header : Header) (rows : List Row) (withdrawn : List String) : Finset String :=
  ((rows.filter fun row => decide (row.outcome.status = .completed) &&
    (row.creditInputs header).all (fun key => !withdrawn.contains key)).map fun row => row.outcome.reward).toFinset

theorem replay_no_new_credit (header : Header) (rows : List Row) (withdrawn : List String) :
    completedRewards header (rows ++ rows) withdrawn = completedRewards header rows withdrawn := by
  simp [completedRewards, List.toFinset_append]

theorem withdrawn_excludes_credit {campaign : Campaign} (valid : campaign.Valid) (withdrawn : List String)
    {row : Row} (present : row ∈ campaign.rows) {key : String}
    (input : key ∈ row.creditInputs campaign.header) (removed : key ∈ withdrawn) :
    row.outcome.reward ∉ completedRewards campaign.header campaign.rows withdrawn := by
  simp only [completedRewards, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true]
  rintro ⟨other, ⟨otherPresent, _, keep⟩, same⟩
  cases exact_reward_identity valid otherPresent present same
  have notRemoved : key ∉ withdrawn := by simpa using List.all_eq_true.mp keep key input
  exact notRemoved removed

theorem noncompleted_excludes_credit {campaign : Campaign} (valid : campaign.Valid) (withdrawn : List String)
    {row : Row} (present : row ∈ campaign.rows) (status : row.outcome.status ≠ .completed) :
    row.outcome.reward ∉ completedRewards campaign.header campaign.rows withdrawn := by
  simp only [completedRewards, List.mem_toFinset, List.mem_map, List.mem_filter, Bool.and_eq_true]
  rintro ⟨other, ⟨otherPresent, completed, _⟩, same⟩
  cases exact_reward_identity valid otherPresent present same
  exact status (of_decide_eq_true completed)

private def text? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def number? := natural? 9223372036854775807

private def header? : Value → Option Header
  | .array [protocol, generation, fit, calibration, confirmation, count, a, f, c, first, sealPosition] => do
    return ⟨← text? protocol, ← text? generation, ← text? fit, ← text? calibration, ← text? confirmation,
      ← number? count, ← number? a, ← number? f, ← number? c, ← number? first, ← number? sealPosition⟩
  | _ => none

private def partition? : Value → Option Partition
  | .string "fit" => some .fit
  | .string "calibration" => some .calibration
  | .string "confirmation" => some .confirmation
  | _ => none

private def status? : Value → Option Status
  | .string "COMPLETED" => some .completed
  | .string "FAILED" => some .failed
  | .string "ABORTED" => some .aborted
  | _ => none

private def sample? (value : Value) : Option Sample := do
  let fields ← object? ["index", "specimen", "observation", "partition"] value
  return ⟨← field? fields "index" >>= number?, ← field? fields "specimen" >>= text?,
    ← field? fields "observation" >>= text?, ← field? fields "partition" >>= partition?⟩

private def run? : Value → Option Run
  | .array [identity, id, protocol, generation, index, specimen, sequence, time] => do
    return ⟨← text? identity, ← text? id, ← text? protocol, ← text? generation,
      ← number? index, ← text? specimen, ← number? sequence, ← number? time⟩
  | _ => none

private def exposure? : Value → Option Exposure
  | .array [identity, run, event, generation, source, parents, lineageSequence, sequence, time] => do
    return ⟨← text? identity, ← text? run, ← text? event, ← text? generation, ← text? source,
      ← array? text? parents, ← number? lineageSequence, ← number? sequence, ← number? time⟩
  | _ => none

private def outcome? : Value → Option Outcome
  | .array [identity, run, exposure, reward, status, lineageSequence, sequence, time] => do
    return ⟨← text? identity, ← text? run, ← text? exposure, ← text? reward, ← status? status,
      ← number? lineageSequence, ← number? sequence, ← number? time⟩
  | _ => none

private def row? : Value → Option Row
  | .array [sample, run, exposure, outcome] => do
    return ⟨← sample? sample, ← run? run, ← exposure? exposure, ← outcome? outcome⟩
  | _ => none

def decodeCampaign : Value → Option Campaign
  | .array [.string "geolean-fixed-campaign-projection/1", header, rows] => do
    return ⟨← header? header, ← array? row? rows⟩
  | _ => none

def replay (original : List UInt8) (limits : Limits := {}) : Option Campaign := do
  let campaign ← decodeBytes decodeCampaign original limits
  guard (campaign.rows.length = campaign.header.sampleSize ∧ campaign.Valid)
  return campaign

theorem replay_sound {original limits campaign} (accepted : replay original limits = some campaign) :
    (∃ document, Grammar.ByteDocument original document ∧ Grammar.Admissible limits original document ∧
      decodeCampaign document = some campaign) ∧ campaign.Valid := by
  obtain ⟨candidate, parsed, rest⟩ := Option.bind_eq_some_iff.mp accepted
  by_cases valid : candidate.rows.length = candidate.header.sampleSize ∧ candidate.Valid
  · have same : candidate = campaign := by simpa [guard, valid] using rest
    subst campaign
    exact ⟨decodeBytes_sound parsed, valid.2⟩
  · simp [guard, valid] at rest

def Campaign.FeedbackBoundary (campaign : Campaign) : Prop :=
  campaign.rows.any (fun row => row.outcome.lineageSequence == campaign.header.firstFeedback) = true ∧
  campaign.rows.all (fun row => decide (row.exposure.sequence < campaign.header.firstFeedback)) = true

instance (campaign : Campaign) : Decidable campaign.FeedbackBoundary := by
  unfold Campaign.FeedbackBoundary
  infer_instance

inductive ProtectedReplayError where
  | projection | feedbackBoundary
  deriving DecidableEq

/-- Replay the profile that records every declared exposure before releasing feedback. -/
def replayProtected (original : List UInt8) (limits : Limits := {}) : Except ProtectedReplayError Campaign := do
  let some campaign := replay original limits | throw .projection
  if campaign.FeedbackBoundary then return campaign
  throw .feedbackBoundary

theorem replayProtected_sound {original limits campaign}
    (accepted : replayProtected original limits = .ok campaign) :
    replay original limits = some campaign ∧ campaign.FeedbackBoundary := by
  unfold replayProtected at accepted
  cases base : replay original limits with
  | none => simp [base] at accepted
  | some candidate =>
    by_cases boundary : candidate.FeedbackBoundary
    · have result : Except.ok candidate = (Except.ok campaign : Except ProtectedReplayError Campaign) := by
        simpa only [base, if_pos boundary] using accepted
      cases Except.ok.inj result
      exact ⟨rfl, boundary⟩
    · simp [base, boundary] at accepted

theorem FeedbackBoundary.every_exposure_before_feedback {campaign : Campaign} {extra}
    (boundary : campaign.FeedbackBoundary) (valid : campaign.ValidWithAudit extra) :
    (∃ first ∈ campaign.rows, first.outcome.lineageSequence = campaign.header.firstFeedback) ∧
    ∀ exposed ∈ campaign.rows, ∀ feedback ∈ campaign.rows,
      exposed.exposure.sequence < feedback.outcome.lineageSequence := by
  obtain ⟨first, exposedBefore⟩ := boundary
  constructor
  · obtain ⟨row, present, atBoundary⟩ := List.any_eq_true.mp first
    exact ⟨row, present, beq_iff_eq.mp atBoundary⟩
  · intro exposed exposedPresent feedback feedbackPresent
    have earlier := of_decide_eq_true (List.all_eq_true.mp exposedBefore exposed exposedPresent)
    have later := (bound_and_ordered valid feedbackPresent).2.2.2.1
    exact lt_of_lt_of_le earlier later

theorem protected_feedback_follows_every_exposure {original limits campaign}
    (accepted : replayProtected original limits = .ok campaign) :
    (∃ first ∈ campaign.rows, first.outcome.lineageSequence = campaign.header.firstFeedback) ∧
    ∀ exposed ∈ campaign.rows, ∀ feedback ∈ campaign.rows,
      exposed.exposure.sequence < feedback.outcome.lineageSequence := by
  obtain ⟨base, boundary⟩ := replayProtected_sound accepted
  exact FeedbackBoundary.every_exposure_before_feedback boundary (replay_sound base).2

structure WitnessedCampaign where
  campaign : Campaign
  witnessSequence : Nat

def WitnessedCampaign.Valid (record : WitnessedCampaign) : Prop :=
  record.campaign.ValidWithAudit [record.witnessSequence] ∧ record.campaign.FeedbackBoundary ∧
    record.campaign.header.activatedCampaign < record.witnessSequence ∧
    record.campaign.rows.all (fun row => decide (row.run.sequence < record.witnessSequence ∧
      record.witnessSequence < row.exposure.lineageSequence)) = true

instance (record : WitnessedCampaign) : Decidable record.Valid := by
  unfold WitnessedCampaign.Valid
  infer_instance

def decodeWitnessedCampaign : Value → Option WitnessedCampaign
  | .array [.string "geolean-witnessed-fixed-campaign-projection/1", witness, campaign] => do
    return ⟨← decodeCampaign campaign, ← number? witness⟩
  | _ => none

/-- The host selects the signed event and retains its original audit position. -/
def replayWitnessed (original : List UInt8) (limits : Limits := {}) : Option WitnessedCampaign := do
  let campaign ← decodeBytes decodeWitnessedCampaign original limits
  guard campaign.Valid
  return campaign

theorem replayWitnessed_sound {original limits record} (accepted : replayWitnessed original limits = some record) :
    (∃ document, Grammar.ByteDocument original document ∧ Grammar.Admissible limits original document ∧
      decodeWitnessedCampaign document = some record) ∧ record.Valid := by
  obtain ⟨parsed, decoded, rest⟩ := Option.bind_eq_some_iff.mp accepted
  by_cases valid : parsed.Valid
  · have same : parsed = record := by simpa [guard, valid] using rest
    subst record
    exact ⟨decodeBytes_sound decoded, valid⟩
  · simp [guard, valid] at rest

theorem witnessed_event_scope {record : WitnessedCampaign} (valid : record.Valid) :
    (record.witnessSequence :: record.campaign.auditSlots).Perm
      (List.range (5 * record.campaign.header.sampleSize + 5)) ∧
    record.witnessSequence ∉ record.campaign.auditSlots ∧
    ∀ row ∈ record.campaign.rows, row.run.sequence < record.witnessSequence ∧
      record.witnessSequence < row.exposure.lineageSequence := by
  obtain ⟨_, _, _, _, slots, _⟩ := valid.1
  exact ⟨slots, (List.nodup_cons.mp (slots.nodup_iff.mpr List.nodup_range)).1,
    fun row present => of_decide_eq_true (List.all_eq_true.mp valid.2.2.2 row present)⟩

#print axioms declared_slot
#print axioms audit_slots_complete
#print axioms bound_and_ordered
#print axioms exact_reward_identity
#print axioms replay_no_new_samples
#print axioms replay_no_new_credit
#print axioms withdrawn_excludes_credit
#print axioms noncompleted_excludes_credit
#print axioms replay_sound
#print axioms replayProtected_sound
#print axioms protected_feedback_follows_every_exposure
#print axioms replayWitnessed_sound
#print axioms witnessed_event_scope

end GeoLean.RecordedRun.FixedCampaign
