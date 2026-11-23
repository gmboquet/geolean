import GeoLean.Validation.DiscrepancyScope

/-! Each change in the registered validation scope must retain the exact
kind, source, endpoints and radius of its own original warrant. -/
namespace GeoLean.Validation.DiscrepancyWarrants

open GeoLean.General (SourceIndex)
open DiscrepancyScope (Plan Profile)
open DiscrepancyTransfer (Budget Stage)

inductive Channel
  | anchor
  | location
  | scale
  | regime
  deriving DecidableEq, Repr

def channels : List Channel := [.anchor, .location, .scale, .regime]

theorem Channel.enrolled (channel : Channel) : channel ∈ channels := by
  cases channel <;> simp [channels]

def Channel.stages : Channel → Stage × Stage
  | .anchor => (.anchor, .anchor)
  | .location => (.anchor, .relocated)
  | .scale => (.relocated, .rescaled)
  | .regime => (.rescaled, .target)

def radius (budget : Budget) : Channel → ℚ
  | .anchor => budget.anchor
  | .location => budget.extrapolation
  | .scale => budget.scale
  | .regime => budget.regime

inductive Kind
  | validatedAnchor
  | observedLocation
  | extrapolation
  | changedScale
  | observedRegime
  | unobservedRegime
  deriving DecidableEq, Repr

def requiredKind (plan : Plan) : Channel → Option Kind
  | .anchor => some .validatedAnchor
  | .location =>
    match plan.locationStatus with
    | .same => none
    | .observed => some .observedLocation
    | .extrapolated => some .extrapolation
  | .scale => if plan.scaleChanged then some .changedScale else none
  | .regime =>
    match plan.regimeStatus with
    | .same => none
    | .observed => some .observedRegime
    | .unobserved => some .unobservedRegime

structure Warrant where
  source : SourceIndex
  candidate : SourceIndex
  quantity : DiscrepancyScope.Quantity
  kind : Kind
  sourceScope : Profile
  targetScope : Profile
  radius : ℚ
  deriving DecidableEq

structure Bundle where
  anchor : Warrant
  location : Option Warrant
  scale : Option Warrant
  regime : Option Warrant
  deriving DecidableEq

def Bundle.atChannel (bundle : Bundle) : Channel → Option Warrant
  | .anchor => some bundle.anchor
  | .location => bundle.location
  | .scale => bundle.scale
  | .regime => bundle.regime

def Bundle.sources (bundle : Bundle) : List SourceIndex :=
  channels.filterMap fun channel => (bundle.atChannel channel).map Warrant.source

def Matches (plan : Plan) (candidate : SourceIndex) (budget : Budget) (channel : Channel)
    (provided : Option Warrant) : Prop :=
  match requiredKind plan channel, provided with
  | none, none => radius budget channel = 0
  | some expected, some warrant =>
    warrant.kind = expected ∧ warrant.candidate = candidate ∧ warrant.quantity = plan.quantity ∧
      warrant.sourceScope = plan.stage channel.stages.1 ∧ warrant.targetScope = plan.stage channel.stages.2 ∧
      warrant.radius = radius budget channel
  | _, _ => False

instance (plan : Plan) (candidate : SourceIndex) (budget : Budget) (channel : Channel) (provided : Option Warrant) :
    Decidable (Matches plan candidate budget channel provided) := by
  unfold Matches
  cases requiredKind plan channel <;> cases provided <;> infer_instance

structure Certificate (plan : Plan) (candidate : SourceIndex) (budget : Budget) (bundle : Bundle) : Type where
  plan_valid : plan.Valid
  budget_valid : budget.Valid
  distinct_warrants : (bundle.sources.map SourceIndex.digest).Nodup
  exact : ∀ channel ∈ channels, Matches plan candidate budget channel (bundle.atChannel channel)

inductive Failure
  | invalidPlan
  | invalidBudget
  | repeatedOriginal
  | unmatchedWarrants
  deriving DecidableEq, Repr

def check (plan : Plan) (candidate : SourceIndex) (budget : Budget) (bundle : Bundle) :
    Except Failure (Certificate plan candidate budget bundle) := do
  if validPlan : plan.Valid then
    if bounded : budget.Valid then
      if unique : (bundle.sources.map SourceIndex.digest).Nodup then
        if exact : ∀ channel ∈ channels, Matches plan candidate budget channel (bundle.atChannel channel) then
          pure ⟨validPlan, bounded, unique, exact⟩
        else throw .unmatchedWarrants
      else throw .repeatedOriginal
    else throw .invalidBudget
  else throw .invalidPlan

theorem Certificate.required_warrant {plan candidate budget bundle}
    (checked : Certificate plan candidate budget bundle) {channel kind}
    (required : requiredKind plan channel = some kind) :
    ∃ warrant, bundle.atChannel channel = some warrant ∧ warrant.kind = kind ∧
      warrant.candidate = candidate ∧ warrant.quantity = plan.quantity ∧
      warrant.sourceScope = plan.stage channel.stages.1 ∧ warrant.targetScope = plan.stage channel.stages.2 ∧
      warrant.radius = radius budget channel := by
  have bound := checked.exact channel channel.enrolled
  cases found : bundle.atChannel channel with
  | none => simp [Matches, required, found] at bound
  | some original =>
    exact ⟨original, rfl, by simpa [Matches, required, found] using bound⟩

theorem Certificate.uncharged_without_transition {plan candidate budget bundle}
    (checked : Certificate plan candidate budget bundle) {channel}
    (unchanged : requiredKind plan channel = none) :
    bundle.atChannel channel = none ∧ radius budget channel = 0 := by
  have bound := checked.exact channel channel.enrolled
  cases found : bundle.atChannel channel with
  | none => exact ⟨rfl, by simpa [Matches, unchanged, found] using bound⟩
  | some original => simp [Matches, unchanged, found] at bound

#print axioms Certificate.required_warrant
#print axioms Certificate.uncharged_without_transition

end GeoLean.Validation.DiscrepancyWarrants
