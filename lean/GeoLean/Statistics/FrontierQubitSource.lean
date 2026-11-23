import GeoLean.Statistics.FrontierClaim
import GeoLean.Statistics.FrontierQubitShots

/-! Original ideal qubit evidence and separate empirical shot accounting. -/
namespace GeoLean.Statistics.FrontierQubitSource

open GeoLean.General (SourceIndex)
open GeoLean.Qubit
open GeoLean.Language.V1.QubitClaims
open GeoLean.Wire
open FrontierQubitShots
open FrontierClaim (MethodOriginals NativeScope Route)
open StatisticalProgramReplay (decodeSourceReference decodeBand)

deriving instance DecidableEq for Initial, Rotation, Operation, Scope, Claim

structure Selected where
  candidate : SourceIndex
  instrument : SourceIndex
  outcomeMeaning : SourceIndex
  claimOriginal : SourceIndex
  claim : Claim
  plan : Plan
  deriving DecidableEq

structure Packet where
  selected : Selected
  ideal : Finding
  shots : List Shot
  counts : Counts
  rates : Rates
  deriving DecidableEq

private def reference? (fields : List (String × Value)) (key : String) : Option SourceIndex :=
  Fields.field? fields key >>= decodeSourceReference

private abbrev rational? := Fields.rational? 256
private abbrev natural? := Fields.natural? 9223372036854775807

private def bool? : Value → Option Bool
  | .bool value => some value
  | _ => none

private def optional? {α : Type} (decode : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => (decode value).map some

private def vector? : Value → Option BlochVector
  | .array [x, y, z] => do return ⟨← rational? x, ← rational? y, ← rational? z⟩
  | _ => none

private def density? : Value → Option HermitianEntries
  | .array [first, second, real, imag] => do
    return ⟨← rational? first, ← rational? second, ← rational? real, ← rational? imag⟩
  | _ => none

private def initial? (value : Value) : Option Initial := do
  let fields ← Fields.object? ["kind", "value"] value
  let encoded ← Fields.field? fields "value"
  match ← Fields.field? fields "kind" with
  | .string "bloch" => return .bloch (← vector? encoded)
  | .string "density" => return .density (← density? encoded)
  | _ => none

private def operation? (value : Value) : Option Operation := do
  let fields ← Fields.object? ["kind", "value"] value
  let encoded ← Fields.field? fields "value"
  match ← Fields.field? fields "kind" with
  | .string "discard" => return .discard (← vector? encoded)
  | .string "select_plus" => return .select true (← vector? encoded)
  | .string "select_minus" => return .select false (← vector? encoded)
  | .string "rotate" =>
    let .array [first, second, third] ← some encoded | none
    return .rotate ⟨← vector? first, ← vector? second, ← vector? third⟩
  | _ => none

private def scope? : Value → Option Scope
  | .string "unconditional" => some .unconditional
  | .string "conditional" => some .conditional
  | .string "joint" => some .joint
  | _ => none

private def claim? (value : Value) : Option Claim := do
  let fields ← Fields.object? ["module", "name", "initial", "operations", "observable", "plus", "scope", "equals"] value
  let .string moduleName ← Fields.field? fields "module" | none
  let .string name ← Fields.field? fields "name" | none
  return ⟨moduleName, name, ← initial? (← Fields.field? fields "initial"),
    ← Fields.array? operation? (← Fields.field? fields "operations"), ← vector? (← Fields.field? fields "observable"),
    ← bool? (← Fields.field? fields "plus"), ← scope? (← Fields.field? fields "scope"),
    ← rational? (← Fields.field? fields "equals")⟩

private def slot? (value : Value) : Option Slot := do
  let fields ← Fields.object? ["original", "preparation"] value
  return ⟨← reference? fields "original", ← reference? fields "preparation"⟩

private def plan? (value : Value) : Option Plan := do
  let fields ← Fields.object? ["preparation_policy", "design", "slots"] value
  let design ← match ← Fields.field? fields "design" with
    | .string "fresh_preparations" => some Design.fresh
    | .string "reused_preparations" => some Design.reused
    | _ => none
  return ⟨← reference? fields "preparation_policy", design,
    ← Fields.array? slot? (← Fields.field? fields "slots")⟩

def decodeSelection (value : Value) : Option Selected := do
  let fields ← Fields.object? ["format", "candidate", "instrument", "outcome_meaning", "claim_original", "claim", "plan"] value
  Fields.literal? "geolean-ideal-qubit-request/1" (← Fields.field? fields "format")
  return ⟨← reference? fields "candidate", ← reference? fields "instrument", ← reference? fields "outcome_meaning",
    ← reference? fields "claim_original", ← claim? (← Fields.field? fields "claim"),
    ← plan? (← Fields.field? fields "plan")⟩

private def outcome? (value : Value) : Option Outcome := do
  let .object root := value | none
  match ← Fields.field? root "kind" with
  | .string "selected" =>
    let fields ← Fields.object? ["kind", "measurement", "plus"] value
    return .selected (← bool? (← Fields.field? fields "plus")) (← reference? fields "measurement")
  | .string "rejected" =>
    let fields ← Fields.object? ["kind", "event"] value
    return .rejected (← reference? fields "event")
  | .string "unavailable" =>
    let fields ← Fields.object? ["kind", "diagnostic"] value
    return .unavailable (← reference? fields "diagnostic")
  | _ => none

private def shot? (value : Value) : Option Shot := do
  let fields ← Fields.object? ["original", "slot", "outcome"] value
  return ⟨← reference? fields "original", ← slot? (← Fields.field? fields "slot"),
    ← outcome? (← Fields.field? fields "outcome")⟩

private def finding? (value : Value) : Option Finding := do
  let fields ← Fields.object? ["selection_probability", "outcome_probability", "claim_probability"] value
  return ⟨← rational? (← Fields.field? fields "selection_probability"),
    ← rational? (← Fields.field? fields "outcome_probability"), ← rational? (← Fields.field? fields "claim_probability")⟩

private def counts? (value : Value) : Option Counts := do
  let fields ← Fields.object? ["accepted", "rejected", "unavailable", "positive"] value
  return ⟨← natural? (← Fields.field? fields "accepted"), ← natural? (← Fields.field? fields "rejected"),
    ← natural? (← Fields.field? fields "unavailable"), ← natural? (← Fields.field? fields "positive")⟩

private def rates? (value : Value) : Option Rates := do
  let fields ← Fields.object? ["acceptance", "outcome"] value
  return ⟨← optional? decodeBand (← Fields.field? fields "acceptance"),
    ← optional? decodeBand (← Fields.field? fields "outcome")⟩

def decodePacket (value : Value) : Option Packet := do
  let fields ← Fields.object? ["format", "selected", "ideal", "shots", "counts", "rates"] value
  Fields.literal? "geolean-ideal-qubit-result/1" (← Fields.field? fields "format")
  return ⟨← decodeSelection (← Fields.field? fields "selected"), ← finding? (← Fields.field? fields "ideal"),
    ← Fields.array? shot? (← Fields.field? fields "shots"), ← counts? (← Fields.field? fields "counts"),
    ← rates? (← Fields.field? fields "rates")⟩

structure Certificate (requestBytes claimBytes reportBytes : List UInt8) (limits : Limits) where
  selected : Selected
  packet : Packet
  exact_request : Fields.decodeBytes decodeSelection requestBytes limits = some selected
  exact_report : Fields.decodeBytes decodePacket reportBytes limits = some packet
  same_selection : packet.selected = selected
  canonical_size : claimBytes.length = selected.claimOriginal.bytes
  ideal_proved : selected.claim.proves claimBytes packet.ideal
  plan_valid : selected.plan.Valid
  shots_aligned : Aligned selected.plan selected.claim.scope packet.shots
  counts_exact : packet.counts = count selected.claim.plus packet.shots
  rates_exact : packet.rates = packet.counts.rates selected.claim.scope

inductive Failure where
  | requestRejected
  | reportRejected
  | selectionMismatch
  | originalClaimMismatch
  | invalidIdealClaim
  | invalidPreparationPlan
  | shotMismatch
  | countsMismatch
  | ratesMismatch
  | referenceSubjectMismatch
  | referenceIdealMismatch
  | freshPreparationReused
  | source (failure : FrontierClaim.Failure)
  deriving DecidableEq, Repr

instance (claim : Claim) (bytes : List UInt8) (finding : Finding) : Decidable (claim.proves bytes finding) := by
  unfold Claim.proves
  infer_instance

def replay (requestBytes claimBytes reportBytes : List UInt8) (limits : Limits) :
    Except Failure (Certificate requestBytes claimBytes reportBytes limits) :=
  match exactRequest : Fields.decodeBytes decodeSelection requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    if plan : selected.plan.Valid then
      if size : claimBytes.length = selected.claimOriginal.bytes then
        match exactReport : Fields.decodeBytes decodePacket reportBytes limits with
        | none => .error .reportRejected
        | some packet =>
          if same : packet.selected = selected then
            if proof : selected.claim.proves claimBytes packet.ideal then
              if shots : Aligned selected.plan selected.claim.scope packet.shots then
                if exactCounts : packet.counts = count selected.claim.plus packet.shots then
                  if exactRates : packet.rates = packet.counts.rates selected.claim.scope then
                    .ok ⟨selected, packet, exactRequest, exactReport, same, size, proof, plan, shots, exactCounts, exactRates⟩
                  else .error .ratesMismatch
                else .error .countsMismatch
              else .error .shotMismatch
            else .error .invalidIdealClaim
          else .error .selectionMismatch
      else .error .originalClaimMismatch
    else .error .invalidPreparationPlan

variable {requestBytes claimBytes reportBytes : List UInt8} {limits : Limits}

theorem Certificate.original_documents (checked : Certificate requestBytes claimBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeSelection value = some checked.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodePacket value = some checked.packet) ∧ checked.selected.claim.source.toUTF8.data.toList = claimBytes :=
  ⟨Fields.decodeBytes_sound checked.exact_request, Fields.decodeBytes_sound checked.exact_report,
    checked.ideal_proved.1⟩

theorem Certificate.original_claim_and_ledger (checked : Certificate requestBytes claimBytes reportBytes limits) :
    checked.selected.claim.proves claimBytes checked.packet.ideal ∧
      checked.packet.counts.total = checked.selected.plan.slots.length ∧
      checked.packet.counts.positive ≤ checked.packet.counts.accepted ∧
      checked.packet.rates = checked.packet.counts.rates checked.selected.claim.scope := by
  have counted := count_keeps_all_outcomes checked.selected.claim.plus checked.packet.shots
  rw [← checked.counts_exact] at counted
  exact ⟨checked.ideal_proved, counted.1.trans checked.shots_aligned.retains_all_slots, counted.2, checked.rates_exact⟩

def route : Scope → Route
  | .unconditional => .idealUnconditional
  | .conditional => .idealConditional
  | .joint => .idealJoint

def Certificate.nativeScope (checked : Certificate requestBytes claimBytes reportBytes limits)
    (originals : MethodOriginals) : NativeScope :=
  let selected := checked.selected
  ⟨⟨route selected.claim.scope, selected.candidate, selected.instrument, selected.outcomeMeaning⟩,
    originals, requestBytes, reportBytes⟩

/-- The independent producer may use an equivalent checked density or Bloch
representation. The selected ordered instruments and target stay identical. -/
def SameExperiment (primary reference : Selected) : Prop :=
  primary.claim.initial.toState = reference.claim.initial.toState ∧
    primary.claim.operations = reference.claim.operations ∧ primary.claim.observable = reference.claim.observable ∧
    primary.claim.plus = reference.claim.plus ∧ primary.claim.scope = reference.claim.scope ∧
    primary.plan.preparationPolicy = reference.plan.preparationPolicy ∧ primary.plan.design = reference.plan.design

instance (primary reference : Selected) : Decidable (SameExperiment primary reference) := by
  unfold SameExperiment
  infer_instance

def FreshPair (primary reference : Plan) : Prop :=
  primary.design = .fresh → ∀ original ∈ primary.preparations, original ∉ reference.preparations

instance (primary reference : Plan) : Decidable (FreshPair primary reference) := by
  unfold FreshPair
  infer_instance

variable {referenceRequest referenceClaim referenceReport : List UInt8}

structure Pair (review : FrontierClaim.Review) (primary : Certificate requestBytes claimBytes reportBytes limits)
    (reference : Certificate referenceRequest referenceClaim referenceReport limits)
    (primaryOriginals referenceOriginals : MethodOriginals) : Prop where
  source : FrontierClaim.Bound review (primary.nativeScope primaryOriginals) (reference.nativeScope referenceOriginals)
  experiment : SameExperiment primary.selected reference.selected
  ideal : primary.packet.ideal = reference.packet.ideal
  fresh : FreshPair primary.selected.plan reference.selected.plan

def bind (review : FrontierClaim.Certificate reviewBytes limits)
    (primary : Certificate requestBytes claimBytes reportBytes limits)
    (reference : Certificate referenceRequest referenceClaim referenceReport limits)
    (primaryOriginals referenceOriginals : MethodOriginals) :
    Except Failure {checked : FrontierClaim.Certificate reviewBytes limits //
      Pair checked.review primary reference primaryOriginals referenceOriginals} := do
  let bound ← (review.bind (primary.nativeScope primaryOriginals)
    (reference.nativeScope referenceOriginals)).mapError .source
  if experiment : SameExperiment primary.selected reference.selected then
    if ideal : primary.packet.ideal = reference.packet.ideal then
      if separate : FreshPair primary.selected.plan reference.selected.plan then
        return ⟨bound.val, bound.property, experiment, ideal, separate⟩
      else .error .freshPreparationReused
    else .error .referenceIdealMismatch
  else .error .referenceSubjectMismatch

theorem Pair.reference_retains_ideal_scope {reviewBytes : List UInt8}
    (review : FrontierClaim.Certificate reviewBytes limits)
    {primary : Certificate requestBytes claimBytes reportBytes limits}
    {reference : Certificate referenceRequest referenceClaim referenceReport limits}
    {primaryOriginals referenceOriginals : MethodOriginals}
    (bound : Pair review.review primary reference primaryOriginals referenceOriginals) :
    review.review.authority = .idealInstrument ∧ primary.packet.ideal = reference.packet.ideal ∧
      reference.selected.claim.proves referenceClaim primary.packet.ideal := by
  have selected := (congrArg FrontierClaim.Scope.route bound.source.primary_scope).symm
  have authority := review.valid.1.trans (congrArg Route.authority selected)
  refine ⟨authority.trans ?_, bound.ideal, bound.ideal.symm ▸ reference.ideal_proved⟩
  change (route primary.selected.claim.scope).authority = .idealInstrument
  cases primary.selected.claim.scope <;> rfl

#print axioms Certificate.original_documents
#print axioms Certificate.original_claim_and_ledger
#print axioms Pair.reference_retains_ideal_scope

end GeoLean.Statistics.FrontierQubitSource
