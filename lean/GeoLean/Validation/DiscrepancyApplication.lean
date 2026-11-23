import GeoLean.Validation.DiscrepancyWarrants

/-! Interpret the selected original warrants on one candidate and the
corresponding physical quantity. Only genuinely changed scopes have
separate error premises. -/
namespace GeoLean.Validation.DiscrepancyApplication

open DiscrepancyScope (Plan Profile)
open DiscrepancyTransfer (Stage Path Warranted)
open DiscrepancyWarrants (Channel Warrant radius requiredKind)

structure Application where
  candidate : Profile → ℝ
  physical : Profile → ℝ

def Application.discrepancy (application : Application) (scope : Profile) : ℝ :=
  application.candidate scope - application.physical scope

def Application.path (application : Application) (plan : Plan) : Path :=
  ⟨application.candidate ∘ plan.stage, application.physical ∘ plan.stage⟩

def Application.Confirms (application : Application) (channel : Channel) (original : Warrant) : Prop :=
  if channel = .anchor then |application.discrepancy original.targetScope| ≤ (original.radius : ℝ)
  else
    |application.discrepancy original.targetScope - application.discrepancy original.sourceScope| ≤
      (original.radius : ℝ)

theorem same_scope_without_warrant (plan : Plan) (channel : Channel)
    (absent : requiredKind plan channel = none) :
    plan.stage channel.stages.1 = plan.stage channel.stages.2 := by
  cases channel with
  | anchor => rfl
  | location =>
    have same : plan.anchor.location = plan.target.location := by
      by_contra different
      by_cases covered : plan.Observed (plan.stage .relocated) <;>
        simp [requiredKind, Plan.locationStatus, different, covered] at absent
    exact congrArg (fun point => Profile.mk point plan.anchor.scale plan.anchor.regime) same
  | scale =>
    have same : plan.anchor.scale = plan.target.scale := by
      by_contra different
      simp [requiredKind, Plan.scaleChanged, different] at absent
    exact congrArg (fun resolution => Profile.mk plan.target.location resolution plan.anchor.regime) same
  | regime =>
    have same : plan.anchor.regime = plan.target.regime := by
      by_contra different
      by_cases covered : plan.Observed plan.target <;>
        simp [requiredKind, Plan.regimeStatus, different, covered] at absent
    exact congrArg (fun regime => Profile.mk plan.target.location plan.target.scale regime) same

variable {plan candidate budget bundle}

private theorem increment
    (checked : DiscrepancyWarrants.Certificate plan candidate budget bundle)
    (application : Application)
    (premises : ∀ channel original, bundle.atChannel channel = some original → application.Confirms channel original)
    (channel : Channel) (transition : channel ≠ .anchor) :
    |(application.path plan).discrepancy channel.stages.2 - (application.path plan).discrepancy channel.stages.1| ≤
      (radius budget channel : ℝ) := by
  cases expected : requiredKind plan channel with
  | none =>
    have same := same_scope_without_warrant plan channel expected
    have zero := (checked.uncharged_without_transition expected).2
    simp [Application.path, Path.discrepancy, same, zero]
  | some kind =>
    obtain ⟨original, retained, _, _, _, origin, target, exactRadius⟩ := checked.required_warrant expected
    have observed := premises channel original retained
    simpa [Application.Confirms, Application.path, Application.discrepancy, Path.discrepancy,
      transition, origin, target, exactRadius] using observed

theorem warranted_path
    (checked : DiscrepancyWarrants.Certificate plan candidate budget bundle)
    (application : Application)
    (premises : ∀ channel original, bundle.atChannel channel = some original → application.Confirms channel original) :
    Warranted (application.path plan) budget := by
  obtain ⟨anchor, retained, _, _, _, _, scope, cap⟩ :=
    checked.required_warrant (channel := .anchor) (kind := .validatedAnchor) rfl
  have anchorPremise := premises .anchor anchor retained
  refine ⟨?_, increment checked application premises .location (by decide),
    increment checked application premises .scale (by decide),
    increment checked application premises .regime (by decide)⟩
  simpa [Application.Confirms, Application.path, Application.discrepancy, Path.discrepancy,
    scope, cap, Channel.stages, radius] using anchorPremise

theorem exact_target_discrepancy
    (checked : DiscrepancyWarrants.Certificate plan candidate budget bundle)
    (application : Application)
    (premises : ∀ channel original, bundle.atChannel channel = some original → application.Confirms channel original) :
    |application.discrepancy plan.target| ≤ (budget.total : ℝ) :=
  (warranted_path checked application premises).target_bound

#print axioms same_scope_without_warrant
#print axioms warranted_path
#print axioms exact_target_discrepancy

end GeoLean.Validation.DiscrepancyApplication
