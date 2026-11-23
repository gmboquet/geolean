import GeoLean.Statistics.InferenceTarget
import Mathlib.Order.Bounds.Basic

/-! Deterministic inversion and causal effects over observationally compatible models. -/
namespace GeoLean.Statistics.IdentifiedSetTarget

open GeoLean.Statistics.InferenceTarget (BoundClaim)
open Set

structure Inverse (Model Reading : Type*) where
  admissible : Set Model
  forward : Model → Reading
  measurements : Set Reading

def Inverse.solutions {Model Reading : Type*} (selected : Inverse Model Reading) : Set Model :=
  {model ∈ selected.admissible | selected.forward model ∈ selected.measurements}

theorem Inverse.solution_iff {Model Reading : Type*} (selected : Inverse Model Reading) (model : Model) :
    model ∈ selected.solutions ↔ model ∈ selected.admissible ∧ selected.forward model ∈ selected.measurements :=
  Iff.rfl

structure Causal (Model ObservedLaw : Type*) where
  admissible : Set Model
  observationalLaw : Model → ObservedLaw
  selectedLaw : ObservedLaw
  effect : Model → ℝ

def Causal.compatible {Model ObservedLaw : Type*} (selected : Causal Model ObservedLaw) : Set Model :=
  {model ∈ selected.admissible | selected.observationalLaw model = selected.selectedLaw}

def Causal.identified {Model ObservedLaw : Type*} (selected : Causal Model ObservedLaw) : Set ℝ :=
  selected.effect '' selected.compatible

theorem Causal.member_iff_compatible_effect {Model ObservedLaw : Type*} (selected : Causal Model ObservedLaw)
    (effect : ℝ) :
    effect ∈ selected.identified ↔ ∃ model ∈ selected.admissible,
      selected.observationalLaw model = selected.selectedLaw ∧ selected.effect model = effect := by
  constructor
  · rintro ⟨model, ⟨admitted, sameLaw⟩, equal⟩
    exact ⟨model, admitted, sameLaw, equal⟩
  · rintro ⟨model, admitted, sameLaw, equal⟩
    exact ⟨model, ⟨admitted, sameLaw⟩, equal⟩

def LowerConclusion (values : Set ℝ) (endpoint : ℝ) : BoundClaim → Prop
  | .outer => endpoint ∈ lowerBounds values
  | .sharp => IsGLB values endpoint
  | .attained => IsLeast values endpoint

def UpperConclusion (values : Set ℝ) (endpoint : ℝ) : BoundClaim → Prop
  | .outer => endpoint ∈ upperBounds values
  | .sharp => IsLUB values endpoint
  | .attained => IsGreatest values endpoint

theorem LowerConclusion.bounds {values : Set ℝ} {lower : ℝ} {kind : BoundClaim}
    (checked : LowerConclusion values lower kind) : lower ∈ lowerBounds values := by
  cases kind with
  | outer => exact checked
  | sharp => exact checked.1
  | attained => exact checked.2

theorem UpperConclusion.bounds {values : Set ℝ} {upper : ℝ} {kind : BoundClaim}
    (checked : UpperConclusion values upper kind) : upper ∈ upperBounds values := by
  cases kind with
  | outer => exact checked
  | sharp => exact checked.1
  | attained => exact checked.2

theorem LowerConclusion.attained_is_sharp {values : Set ℝ} {lower : ℝ}
    (checked : LowerConclusion values lower .attained) : LowerConclusion values lower .sharp :=
  IsLeast.isGLB checked

theorem UpperConclusion.attained_is_sharp {values : Set ℝ} {upper : ℝ}
    (checked : UpperConclusion values upper .attained) : UpperConclusion values upper .sharp :=
  IsGreatest.isLUB checked

theorem LowerConclusion.sharp_can_be_approached {values : Set ℝ} {lower : ℝ}
    (checked : LowerConclusion values lower .sharp) (radius : ℝ) (positive : 0 < radius) :
    ∃ value ∈ values, value < lower + radius := by
  have sharp : IsGLB values lower := checked
  by_contra! missing
  exact (not_le_of_gt (lt_add_of_pos_right lower positive)) (sharp.2 missing)

theorem UpperConclusion.sharp_can_be_approached {values : Set ℝ} {upper : ℝ}
    (checked : UpperConclusion values upper .sharp) (radius : ℝ) (positive : 0 < radius) :
    ∃ value ∈ values, upper - radius < value := by
  have sharp : IsLUB values upper := checked
  by_contra! missing
  exact (not_le_of_gt (sub_lt_self upper positive)) (sharp.2 missing)

theorem Causal.effect_enclosed {Model ObservedLaw : Type*} {selected : Causal Model ObservedLaw}
    {lower upper : ℝ} {lowerKind upperKind : BoundClaim}
    (left : LowerConclusion selected.identified lower lowerKind)
    (right : UpperConclusion selected.identified upper upperKind) {model : Model}
    (compatible : model ∈ selected.compatible) : selected.effect model ∈ Set.Icc lower upper := by
  have member : selected.effect model ∈ selected.identified := ⟨model, compatible, rfl⟩
  exact ⟨left.bounds member, right.bounds member⟩

theorem Causal.attained_lower_has_compatible_model {Model ObservedLaw : Type*}
    {selected : Causal Model ObservedLaw} {lower : ℝ}
    (claim : LowerConclusion selected.identified lower .attained) :
    ∃ model ∈ selected.admissible,
      selected.observationalLaw model = selected.selectedLaw ∧ selected.effect model = lower :=
  (selected.member_iff_compatible_effect lower).1 claim.1

theorem Causal.attained_upper_has_compatible_model {Model ObservedLaw : Type*}
    {selected : Causal Model ObservedLaw} {upper : ℝ}
    (claim : UpperConclusion selected.identified upper .attained) :
    ∃ model ∈ selected.admissible,
      selected.observationalLaw model = selected.selectedLaw ∧ selected.effect model = upper :=
  (selected.member_iff_compatible_effect upper).1 claim.1

#print axioms Inverse.solution_iff
#print axioms Causal.member_iff_compatible_effect
#print axioms LowerConclusion.attained_is_sharp
#print axioms UpperConclusion.attained_is_sharp
#print axioms LowerConclusion.sharp_can_be_approached
#print axioms UpperConclusion.sharp_can_be_approached
#print axioms Causal.effect_enclosed
#print axioms Causal.attained_lower_has_compatible_model
#print axioms Causal.attained_upper_has_compatible_model

end GeoLean.Statistics.IdentifiedSetTarget
