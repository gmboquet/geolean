import GeoLean.General.ScientificTypes
import GeoLean.Validation.DiscrepancyTransfer

/-! Exact scope comparison keeps the quantity, units and physical frames
fixed. Extrapolation and new regimes are assessed against selected original
coverage at the applicable location, scale and regime. -/
namespace GeoLean.Validation.DiscrepancyScope

open GeoLean.General (SourceIndex)
open DiscrepancyTransfer (Stage)

structure Axis where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Axis.Valid (axis : Axis) : Prop := axis.lower ≤ axis.upper

def Axis.Covers (outer inner : Axis) : Prop :=
  outer.lower ≤ inner.lower ∧ inner.upper ≤ outer.upper

structure Location where
  x : Axis
  y : Axis
  time : Axis
  deriving DecidableEq

def Location.Valid (location : Location) : Prop :=
  location.x.Valid ∧ location.y.Valid ∧ location.time.Valid

def Location.Covers (outer inner : Location) : Prop :=
  outer.x.Covers inner.x ∧ outer.y.Covers inner.y ∧ outer.time.Covers inner.time

structure Scale where
  x : ℚ
  y : ℚ
  time : ℚ
  operator : SourceIndex
  deriving DecidableEq

def Scale.Valid (scale : Scale) : Prop :=
  0 < scale.x ∧ 0 < scale.y ∧ 0 < scale.time

structure Quantity where
  original : SourceIndex
  unit : SourceIndex
  spatialFrame : SourceIndex
  timeFrame : SourceIndex
  deriving DecidableEq

structure Profile where
  location : Location
  scale : Scale
  regime : String
  deriving DecidableEq

def Profile.Valid (profile : Profile) : Prop :=
  profile.location.Valid ∧ profile.scale.Valid ∧ profile.regime ≠ ""

instance (profile : Profile) : Decidable profile.Valid := by
  unfold Profile.Valid Location.Valid Axis.Valid Scale.Valid
  infer_instance

structure Observation where
  scope : Profile
  source : SourceIndex
  deriving DecidableEq

def Observation.Covers (observed : Observation) (requested : Profile) : Prop :=
  observed.scope.location.Covers requested.location ∧
    observed.scope.scale = requested.scale ∧ observed.scope.regime = requested.regime

instance (observed : Observation) (requested : Profile) : Decidable (observed.Covers requested) := by
  unfold Observation.Covers Location.Covers Axis.Covers
  infer_instance

structure Plan where
  quantity : Quantity
  anchor : Profile
  target : Profile
  observed : List Observation
  deriving DecidableEq

def Plan.Observed (plan : Plan) (requested : Profile) : Prop :=
  ∃ original ∈ plan.observed, original.Covers requested

instance (plan : Plan) (requested : Profile) : Decidable (plan.Observed requested) := by
  unfold Plan.Observed
  infer_instance

def Plan.Valid (plan : Plan) : Prop :=
  plan.anchor.Valid ∧ plan.target.Valid ∧
    (∀ original ∈ plan.observed, original.scope.Valid) ∧ plan.Observed plan.anchor

instance (plan : Plan) : Decidable plan.Valid := by
  unfold Plan.Valid
  infer_instance

def Plan.stage (plan : Plan) : Stage → Profile
  | .anchor => plan.anchor
  | .relocated => { plan.anchor with location := plan.target.location }
  | .rescaled => { plan.target with regime := plan.anchor.regime }
  | .target => plan.target

inductive LocationStatus
  | same
  | observed
  | extrapolated
  deriving DecidableEq, Repr

def Plan.locationStatus (plan : Plan) : LocationStatus :=
  if plan.anchor.location = plan.target.location then .same
  else if plan.Observed (plan.stage .relocated) then .observed else .extrapolated

inductive RegimeStatus
  | same
  | observed
  | unobserved
  deriving DecidableEq, Repr

def Plan.regimeStatus (plan : Plan) : RegimeStatus :=
  if plan.anchor.regime = plan.target.regime then .same
  else if plan.Observed plan.target then .observed else .unobserved

def Plan.scaleChanged (plan : Plan) : Bool := decide (plan.anchor.scale ≠ plan.target.scale)

theorem Plan.extrapolated_iff (plan : Plan) :
    plan.locationStatus = .extrapolated ↔
      plan.anchor.location ≠ plan.target.location ∧ ¬plan.Observed (plan.stage .relocated) := by
  by_cases location : plan.anchor.location = plan.target.location
  · simp [Plan.locationStatus, location]
  · by_cases coverage : plan.Observed (plan.stage .relocated) <;> simp [Plan.locationStatus, location, coverage]

theorem Plan.unobserved_regime_iff (plan : Plan) :
    plan.regimeStatus = .unobserved ↔ plan.anchor.regime ≠ plan.target.regime ∧ ¬plan.Observed plan.target := by
  by_cases regime : plan.anchor.regime = plan.target.regime
  · simp [Plan.regimeStatus, regime]
  · by_cases coverage : plan.Observed plan.target <;> simp [Plan.regimeStatus, regime, coverage]

theorem Plan.stages_preserve_other_axes (plan : Plan) :
    (plan.stage .relocated).scale = plan.anchor.scale ∧ (plan.stage .relocated).regime = plan.anchor.regime ∧
      (plan.stage .rescaled).location = plan.target.location ∧ (plan.stage .rescaled).regime = plan.anchor.regime ∧
      (plan.stage .target).location = (plan.stage .rescaled).location ∧
      (plan.stage .target).scale = (plan.stage .rescaled).scale := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms Plan.extrapolated_iff
#print axioms Plan.unobserved_regime_iff
#print axioms Plan.stages_preserve_other_axes

end GeoLean.Validation.DiscrepancyScope
