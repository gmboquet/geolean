import GeoLean.Validation.AssemblageSpecimenAncestry

/-! Reopen the original calibration plan and reference register. Their
registered streams, opportunities and risk remain separate from the
subsequent measured responses and calibration calculation. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource (digest? identifier? probability?)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded)

inductive ReferenceKind
  | reference
  | processBlank
  deriving DecidableEq, Repr

def decodeReferenceKind : Value → Option ReferenceKind
  | .string "reference" => some .reference
  | .string "process-blank" => some .processBlank
  | _ => none

structure ReferenceTrial where
  trial : String
  family : String
  genealogy : String
  kind : ReferenceKind

def decodeReferenceTrial (value : Value) : Option ReferenceTrial := do
  let fields ← Fields.object? ["trial", "family", "genealogy", "kind"] value
  return ⟨← Fields.field? fields "trial" >>= identifier?, ← Fields.field? fields "family" >>= identifier?,
    ← Fields.field? fields "genealogy" >>= digest?, ← Fields.field? fields "kind" >>= decodeReferenceKind⟩

structure ReferencePlan where
  assay : String
  regime : String
  risk : ℚ
  dyadicBits : ℕ
  refinementDepth : ℕ
  trials : List ReferenceTrial

def decodeReferencePlan (value : Value) : Option ReferencePlan := do
  let fields ← Fields.object? ["format", "assay", "regime", "risk", "dyadic_bits", "refinement_depth", "trials"] value
  Fields.literal? "scicert-joint-fossil-reference-plan/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "assay" >>= digest?, ← Fields.field? fields "regime" >>= identifier?,
    ← Fields.field? fields "risk" >>= probability?, ← Fields.field? fields "dyadic_bits" >>= Fields.natural? 32,
    ← Fields.field? fields "refinement_depth" >>= Fields.natural? 12,
    ← Fields.field? fields "trials" >>= Fields.array? decodeReferenceTrial⟩

def ReferencePlan.Valid (plan : ReferencePlan) : Prop :=
  (0 < plan.risk ∧ plan.risk < 1) ∧ (1 ≤ plan.dyadicBits ∧ plan.dyadicBits ≤ 32) ∧ plan.refinementDepth ≤ 12 ∧
    (0 < plan.trials.length ∧ plan.trials.length ≤ 1024) ∧
    (plan.trials.map ReferenceTrial.trial).Nodup ∧ (plan.trials.map ReferenceTrial.family).Nodup

instance (plan : ReferencePlan) : Decidable plan.Valid := by
  unfold ReferencePlan.Valid
  infer_instance

structure ReferenceStreams where
  reference : String
  taphonomy : String
  classification : String

def ReferenceStreams.digests (streams : ReferenceStreams) : List String :=
  [streams.reference, streams.taphonomy, streams.classification]

def decodeReferenceStreams (value : Value) : Option ReferenceStreams := do
  let fields ← Fields.object? ["reference", "taphonomy", "classification"] value
  return ⟨← Fields.field? fields "reference" >>= digest?, ← Fields.field? fields "taphonomy" >>= digest?,
    ← Fields.field? fields "classification" >>= digest?⟩

structure ReferenceRegister where
  plan : String
  streams : ReferenceStreams

def decodeReferenceRegister (value : Value) : Option ReferenceRegister := do
  let fields ← Fields.object? ["format", "calibration_plan", "streams"] value
  Fields.literal? "scicert-joint-fossil-reference-register/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "calibration_plan" >>= digest?,
    ← Fields.field? fields "streams" >>= decodeReferenceStreams⟩

def assayRegime? : Value → Option String
  | .object fields => Fields.field? fields "regime" >>= identifier?
  | _ => none

def referenceDigests (plan : ReferencePlan) (register : ReferenceRegister) : List String :=
  plan.trials.map ReferenceTrial.genealogy ++ register.streams.digests

structure ReferenceOriginal (evidence : List Document) (digest : String) where
  original : Document
  enrolled : original ∈ evidence
  exact_digest : original.measured.digest = digest

def selectReferenceOriginal (evidence : List Document) (digest : String) : Option (ReferenceOriginal evidence digest) :=
  match checked : evidence.find? (fun original => original.measured.digest == digest) with
  | none => none
  | some original =>
    some ⟨original, List.mem_of_find?_eq_some checked,
      beq_iff_eq.mp (List.find?_some (p := fun (item : Document) => item.measured.digest == digest) checked)⟩

inductive ReferenceRegistrationFailure
  | missingPlan
  | missingRegister
  | rejectedPlan
  | rejectedRegister
  | assayMismatch
  | planMismatch
  | invalidPlan
  | referenceFamilyMismatch
  | reusedSource
  | sourceExposure
  | familyExposure
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : ReferenceRegistrationFailure) :
    Except ReferenceRegistrationFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def decodeOriginal {α : Type} (decode : Value → Option α) (original : Document) (limits : Limits)
    (failure : ReferenceRegistrationFailure) : Except ReferenceRegistrationFailure (Decoded decode original limits) :=
  match exact : Fields.decodeBytes decode original.contents limits with
  | none => .error failure
  | some found => .ok ⟨found, exact⟩

private def requireOriginal (evidence : List Document) (digest : String) (failure : ReferenceRegistrationFailure) :
    Except ReferenceRegistrationFailure (ReferenceOriginal evidence digest) :=
  match selectReferenceOriginal evidence digest with
  | none => .error failure
  | some original => .ok original

def referenceExcludedSources {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    (ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal) : List SourceIndex :=
  [registerSelection.register, registerSelection.chronology, assayPin, ancestryPin, selection.packet] ++
    selection.evidence ++ lineage.checked.rows.flatMap CheckedLineageRow.sources ++
    ancestry.decoded.val.entries.flatMap SpecimenAncestry.roots ++ ancestry.decoded.val.exposed ++ exposure.sources

structure CheckedReferenceRegistration {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    (ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal) where
  plan_original : ReferenceOriginal evidence replay.decoded.val.calibration.plan
  register_original : ReferenceOriginal evidence replay.decoded.val.calibration.register
  plan : Decoded decodeReferencePlan plan_original.original limits
  register : Decoded decodeReferenceRegister register_original.original limits
  scope : plan.val.assay = assayPin.digest ∧ assayRegime? acquisition.assay.val = some plan.val.regime
  exact_plan : register.val.plan = plan_original.original.measured.digest
  valid : plan.val.Valid
  exact_families : (plan.val.trials.map ReferenceTrial.family).Perm replay.decoded.val.calibration.referenceFamilies
  distinct : (referenceDigests plan.val register.val).Nodup
  source_split : familyDisjoint (referenceDigests plan.val register.val)
    ((referenceExcludedSources ancestry).map SourceIndex.digest) = true
  family_split : familyDisjoint (plan.val.trials.map ReferenceTrial.family)
    (lineage.checked.rows.map (fun row => row.record.family) ++ exposure.families) = true

def checkReferenceRegistration {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    (ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal) :
    Except ReferenceRegistrationFailure (CheckedReferenceRegistration ancestry) := do
  let planSource ← requireOriginal evidence replay.decoded.val.calibration.plan .missingPlan
  let registerSource ← requireOriginal evidence replay.decoded.val.calibration.register .missingRegister
  let plan ← decodeOriginal decodeReferencePlan planSource.original limits .rejectedPlan
  let reference ← decodeOriginal decodeReferenceRegister registerSource.original limits .rejectedRegister
  let scope ← require (plan.val.assay = assayPin.digest ∧ assayRegime? acquisition.assay.val = some plan.val.regime)
    .assayMismatch
  let joined ← require (reference.val.plan = planSource.original.measured.digest) .planMismatch
  let valid ← require plan.val.Valid .invalidPlan
  let matchFamilies ← require ((plan.val.trials.map ReferenceTrial.family).Perm replay.decoded.val.calibration.referenceFamilies)
    .referenceFamilyMismatch
  let distinct ← require (referenceDigests plan.val reference.val).Nodup .reusedSource
  let sourceSplit ← require (familyDisjoint (referenceDigests plan.val reference.val)
    ((referenceExcludedSources ancestry).map SourceIndex.digest) = true) .sourceExposure
  let familySplit ← require (familyDisjoint (plan.val.trials.map ReferenceTrial.family)
    (lineage.checked.rows.map (fun row => row.record.family) ++ exposure.families) = true) .familyExposure
  return ⟨planSource, registerSource, plan, reference, scope.down, joined.down, valid.down,
    matchFamilies.down, distinct.down, sourceSplit.down, familySplit.down⟩

theorem CheckedReferenceRegistration.reference_disjoint {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    (checked : CheckedReferenceRegistration ancestry) :
    List.Disjoint (referenceDigests checked.plan.val checked.register.val)
      ((referenceExcludedSources ancestry).map SourceIndex.digest) ∧
    List.Disjoint (checked.plan.val.trials.map ReferenceTrial.family)
      (lineage.checked.rows.map (fun row => row.record.family) ++ exposure.families) :=
  ⟨familyDisjoint_sound checked.source_split, familyDisjoint_sound checked.family_split⟩

theorem CheckedReferenceRegistration.reference_scope {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    (checked : CheckedReferenceRegistration ancestry) :
    checked.plan.val.assay = assayPin.digest ∧
      assayRegime? acquisition.assay.val = some checked.plan.val.regime ∧
      checked.register.val.plan = replay.decoded.val.calibration.plan :=
  ⟨checked.scope.1, checked.scope.2, checked.exact_plan.trans checked.plan_original.exact_digest⟩

#print axioms CheckedReferenceRegistration.reference_disjoint
#print axioms CheckedReferenceRegistration.reference_scope

end GeoLean.Validation.AssemblageObservation
