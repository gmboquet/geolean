import GeoLean.Validation.AssemblageReferenceRegistration

/-! The three original reference acquisition streams retain their
registered trial identities and measured outcomes. A null physical
mask is an unresolved measurement, while an empty mask is observed zero. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource (Call decodeCalls digest? identifier? mask?)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded)

inductive ReferenceStage
  | reference
  | taphonomy
  | classification
  deriving DecidableEq, Repr

def ReferenceStage.key : ReferenceStage → String
  | .reference => "reference"
  | .taphonomy => "taphonomy"
  | .classification => "classification"

def ReferenceStage.methodIndex : ReferenceStage → ℕ
  | .reference => 1
  | .taphonomy => 2
  | .classification => 3

def ReferenceStreams.digest (streams : ReferenceStreams) : ReferenceStage → String
  | .reference => streams.reference
  | .taphonomy => streams.taphonomy
  | .classification => streams.classification

inductive ReferenceReading : ReferenceStage → Type
  | truth (known : Option ℕ) : ReferenceReading .reference
  | physical (preserved recovered : Option ℕ) : ReferenceReading .taphonomy
  | classified (calls : List Call) : ReferenceReading .classification

def ReferenceStage.readingFields : ReferenceStage → List String
  | .reference => ["true_taxa"]
  | .taphonomy => ["preserved", "recovered"]
  | .classification => ["calls"]

private def nullableMask? (taxa : List String) : Value → Option (Option ℕ)
  | .null => some none
  | value => (mask? taxa value).map some

def decodeReferenceReading (taxa : List String) (fields : List (String × Value)) :
    (stage : ReferenceStage) → Option (ReferenceReading stage)
  | .reference => do
    return .truth (← Fields.field? fields "true_taxa" >>= nullableMask? taxa)
  | .taphonomy => do
    return .physical (← Fields.field? fields "preserved" >>= nullableMask? taxa)
      (← Fields.field? fields "recovered" >>= nullableMask? taxa)
  | .classification => do
    return .classified (← Fields.field? fields "calls" >>= decodeCalls taxa true)

structure StreamTrial (stage : ReferenceStage) where
  trial : String
  family : String
  opportunities : ℕ
  reading : ReferenceReading stage

def decodeStreamTrial (stage : ReferenceStage) (taxa : List String) (value : Value) : Option (StreamTrial stage) := do
  let fields ← Fields.object? (["trial", "family", "opportunities"] ++ stage.readingFields) value
  return ⟨← Fields.field? fields "trial" >>= identifier?, ← Fields.field? fields "family" >>= identifier?,
    ← Fields.field? fields "opportunities" >>= Fields.natural? 1, ← decodeReferenceReading taxa fields stage⟩

structure ReferenceStream (stage : ReferenceStage) where
  assay : String
  acquisition : String
  method : String
  trials : List (StreamTrial stage)
  upstream : List String

def decodeReferenceStream (stage : ReferenceStage) (taxa : List String) (value : Value) :
    Option (ReferenceStream stage) := do
  let fields ← Fields.object? ["format", "role", "assay", "acquisition", "method", "trials", "upstream"] value
  Fields.literal? "scicert-joint-fossil-assay-acquisition/1" (← Fields.field? fields "format")
  Fields.literal? stage.key (← Fields.field? fields "role")
  return ⟨← Fields.field? fields "assay" >>= digest?, ← Fields.field? fields "acquisition" >>= identifier?,
    ← Fields.field? fields "method" >>= digest?, ← Fields.field? fields "trials" >>= Fields.array? (decodeStreamTrial stage taxa),
    ← Fields.field? fields "upstream" >>= Fields.array? digest?⟩

def ReferenceTrial.key (trial : ReferenceTrial) : String × String :=
  (trial.trial, trial.family)

def StreamTrial.key {stage} (trial : StreamTrial stage) : String × String :=
  (trial.trial, trial.family)

inductive ReferenceStreamFailure
  | originalMismatch
  | wrongStream
  | rejectedStream
  | wrongMethod
  | trialMismatch
  | effortMismatch
  | invalidUpstream
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : ReferenceStreamFailure) :
    Except ReferenceStreamFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

structure CheckedReferenceStream {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    (registration : CheckedReferenceRegistration ancestry) (stage : ReferenceStage)
    (selected : SourceIndex) (original : Document) where
  exact_original : original.Binds selected
  exact_role : selected.digest = registration.register.val.streams.digest stage
  decoded : Decoded (decodeReferenceStream stage replay.decoded.val.assay.taxa) original limits
  scope : decoded.val.assay = assayPin.digest ∧
    replay.decoded.val.assay.sources[stage.methodIndex]? = some decoded.val.method
  exact_trials : (decoded.val.trials.map StreamTrial.key).Perm (registration.plan.val.trials.map ReferenceTrial.key)
  unit_opportunities : decoded.val.trials.all (fun trial => decide (trial.opportunities = 1)) = true
  upstream : decoded.val.upstream.length ≤ 64 ∧ (selected.digest :: decoded.val.upstream).Nodup

def checkReferenceStream {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    (registration : CheckedReferenceRegistration ancestry) (stage : ReferenceStage) (selected : SourceIndex)
    (original : Document) : Except ReferenceStreamFailure (CheckedReferenceStream registration stage selected original) := do
  let bound ← require (original.Binds selected) .originalMismatch
  let role ← require (selected.digest = registration.register.val.streams.digest stage) .wrongStream
  match parsed : Fields.decodeBytes (decodeReferenceStream stage replay.decoded.val.assay.taxa) original.contents limits with
  | none => .error .rejectedStream
  | some stream =>
    let scope ← require (stream.assay = assayPin.digest ∧
      replay.decoded.val.assay.sources[stage.methodIndex]? = some stream.method) .wrongMethod
    let roster ← require ((stream.trials.map StreamTrial.key).Perm (registration.plan.val.trials.map ReferenceTrial.key))
      .trialMismatch
    let effort ← require (stream.trials.all (fun trial => decide (trial.opportunities = 1)) = true) .effortMismatch
    let upstream ← require (stream.upstream.length ≤ 64 ∧ (selected.digest :: stream.upstream).Nodup) .invalidUpstream
    return ⟨bound.down, role.down, ⟨stream, parsed⟩, scope.down, roster.down, effort.down, upstream.down⟩

theorem CheckedReferenceStream.trial_support {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {stage selected original}
    (checked : CheckedReferenceStream registration stage selected original)
    {trial : StreamTrial stage} (present : trial ∈ checked.decoded.val.trials) :
    trial.opportunities = 1 ∧ ∃ enrolled ∈ registration.plan.val.trials, enrolled.key = trial.key := by
  refine ⟨of_decide_eq_true (List.all_eq_true.mp checked.unit_opportunities trial present), ?_⟩
  exact List.mem_map.mp (checked.exact_trials.mem_iff.mp (List.mem_map.mpr ⟨trial, present, rfl⟩))

#print axioms CheckedReferenceStream.trial_support

end GeoLean.Validation.AssemblageObservation
