import GeoLean.Validation.DiscrepancyTransferDocument

/-! Original selected applicability criteria and a report specific to a
conditional mathematical bound. -/
namespace GeoLean.Validation.DiscrepancyTransferRequest

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (ref?)
open DiscrepancyTransfer (Budget)
open DiscrepancyScope (Plan Profile LocationStatus RegimeStatus)
open DiscrepancyWarrants (Channel Kind Bundle channels radius requiredKind)
open DiscrepancyTransferDocument (SelectedObservation SelectedWarrant quantity? profile?)

structure EvidencePins where
  original : SourceIndex
  evidence : SourceIndex
  deriving DecidableEq

structure WarrantPins where
  anchor : EvidencePins
  location : Option EvidencePins
  scale : Option EvidencePins
  regime : Option EvidencePins
  deriving DecidableEq

def WarrantPins.atChannel (pins : WarrantPins) : Channel → Option EvidencePins
  | .anchor => some pins.anchor
  | .location => pins.location
  | .scale => pins.scale
  | .regime => pins.regime

structure Request where
  candidate : SourceIndex
  quantity : DiscrepancyScope.Quantity
  anchor : Profile
  target : Profile
  observations : List SelectedObservation
  warrants : WarrantPins
  budget : Budget
  tolerance : ℚ
  deriving DecidableEq

def Request.plan (request : Request) : Plan :=
  ⟨request.quantity, request.anchor, request.target, request.observations.map SelectedObservation.observation⟩

def Request.selected (request : Request) (channel : Channel) (kind : Kind) (pins : EvidencePins) : SelectedWarrant :=
  ⟨⟨pins.original, request.candidate, request.quantity, kind, request.plan.stage channel.stages.1,
    request.plan.stage channel.stages.2, radius request.budget channel⟩, pins.evidence⟩

def Request.selectedTransition (request : Request) (channel : Channel) : Option SelectedWarrant := do
  let kind ← requiredKind request.plan channel
  let pins ← request.warrants.atChannel channel
  return request.selected channel kind pins

def Request.bundle (request : Request) : Bundle :=
  ⟨(request.selected .anchor .validatedAnchor request.warrants.anchor).warrant,
    (request.selectedTransition .location).map SelectedWarrant.warrant,
    (request.selectedTransition .scale).map SelectedWarrant.warrant,
    (request.selectedTransition .regime).map SelectedWarrant.warrant⟩

def Request.RolesExact (request : Request) : Prop :=
  ∀ channel ∈ channels, (request.warrants.atChannel channel).isSome = (requiredKind request.plan channel).isSome

instance (request : Request) : Decidable request.RolesExact := by
  unfold Request.RolesExact
  infer_instance

inductive ConditionalStatus
  | withinLimit
  | unresolved
  deriving DecidableEq, Repr

structure Projection where
  location : LocationStatus
  scaleChanged : Bool
  regime : RegimeStatus
  upper : ℚ
  status : ConditionalStatus
  deriving DecidableEq

def Request.projection (request : Request) : Projection :=
  ⟨request.plan.locationStatus, request.plan.scaleChanged, request.plan.regimeStatus, request.budget.total,
    if request.budget.total ≤ request.tolerance then .withinLimit else .unresolved⟩

theorem Request.within_limit_iff (request : Request) :
    request.projection.status = .withinLimit ↔ request.budget.total ≤ request.tolerance := by
  by_cases covered : request.budget.total ≤ request.tolerance <;> simp [Request.projection, covered]

private def evidencePins? (value : Value) : Option EvidencePins := do
  let fields ← Fields.object? ["original", "evidence"] value
  return ⟨← ref? fields "original", ← ref? fields "evidence"⟩

private def optionalEvidence? : Value → Option (Option EvidencePins)
  | .null => some none
  | value => some <$> evidencePins? value

private def warrantPins? (value : Value) : Option WarrantPins := do
  let fields ← Fields.object? ["anchor", "location", "scale", "regime"] value
  return ⟨← evidencePins? (← Fields.field? fields "anchor"),
    ← optionalEvidence? (← Fields.field? fields "location"), ← optionalEvidence? (← Fields.field? fields "scale"),
    ← optionalEvidence? (← Fields.field? fields "regime")⟩

private def cover? (bits : ℕ) (quantity : DiscrepancyScope.Quantity) (value : Value) : Option SelectedObservation := do
  let fields ← Fields.object? ["scope", "original", "evidence"] value
  return ⟨quantity, ⟨← profile? bits (← Fields.field? fields "scope"), ← ref? fields "original"⟩,
    ← ref? fields "evidence"⟩

private def budget? (bits : ℕ) (value : Value) : Option Budget := do
  let fields ← Fields.object? ["anchor", "location", "scale", "regime"] value
  return ⟨← Fields.rational? bits (← Fields.field? fields "anchor"),
    ← Fields.rational? bits (← Fields.field? fields "location"),
    ← Fields.rational? bits (← Fields.field? fields "scale"),
    ← Fields.rational? bits (← Fields.field? fields "regime")⟩

def decodeRequest (bits : ℕ) (value : Value) : Option Request := do
  let fields ← Fields.object? ["format", "candidate", "quantity", "anchor", "target", "observations", "warrants",
    "budget", "tolerance"] value
  Fields.literal? "geolean-validation-discrepancy-transfer/1" (← Fields.field? fields "format")
  let quantity ← quantity? (← Fields.field? fields "quantity")
  return ⟨← ref? fields "candidate", quantity, ← profile? bits (← Fields.field? fields "anchor"),
    ← profile? bits (← Fields.field? fields "target"),
    ← Fields.array? (cover? bits quantity) (← Fields.field? fields "observations"),
    ← warrantPins? (← Fields.field? fields "warrants"), ← budget? bits (← Fields.field? fields "budget"),
    ← Fields.rational? bits (← Fields.field? fields "tolerance")⟩

structure Report where
  request : SourceIndex
  result : Projection

private def locationStatus? : Value → Option LocationStatus
  | .string "same" => some .same
  | .string "observed" => some .observed
  | .string "extrapolated" => some .extrapolated
  | _ => none

private def regimeStatus? : Value → Option RegimeStatus
  | .string "same" => some .same
  | .string "observed" => some .observed
  | .string "unobserved" => some .unobserved
  | _ => none

private def conditionalStatus? : Value → Option ConditionalStatus
  | .string "within-limit" => some .withinLimit
  | .string "unresolved" => some .unresolved
  | _ => none

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "request", "location", "scale_changed", "regime", "upper", "conditional"] value
  Fields.literal? "geolean-validation-discrepancy-transfer-result/1" (← Fields.field? fields "format")
  let .bool scaleChanged ← Fields.field? fields "scale_changed" | none
  return ⟨← ref? fields "request", ⟨← locationStatus? (← Fields.field? fields "location"), scaleChanged,
    ← regimeStatus? (← Fields.field? fields "regime"), ← Fields.rational? bits (← Fields.field? fields "upper"),
    ← conditionalStatus? (← Fields.field? fields "conditional")⟩⟩

#print axioms Request.within_limit_iff

end GeoLean.Validation.DiscrepancyTransferRequest
