import GeoLean.Statistics.Importance
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Event-local importance weighting with a finite moment instead of a uniform bound. -/
namespace GeoLean.Statistics.ImportanceMoment

open MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Only the target restriction to the selected measurable event needs
absolute continuity with respect to the proposal. -/
structure EventDensity (target proposal : Measure Ω) (event : Set Ω) where
  event_measurable : MeasurableSet event
  density : Ω → ℝ≥0∞
  density_measurable : Measurable density
  density_finite : ∀ᵐ x ∂proposal, density x < ∞
  exact_restriction : target.restrict event = proposal.withDensity density

noncomputable def EventDensity.weight {target proposal : Measure Ω} {event : Set Ω}
    (witness : EventDensity target proposal event) (x : Ω) : ℝ :=
  (witness.density x).toReal

theorem EventDensity.weight_measurable {target proposal : Measure Ω} {event : Set Ω}
    (witness : EventDensity target proposal event) : Measurable witness.weight :=
  witness.density_measurable.ennreal_toReal

theorem EventDensity.event_local_support {target proposal : Measure Ω} {event : Set Ω}
    (witness : EventDensity target proposal event) : target.restrict event ≪ proposal := by
  rw [witness.exact_restriction]
  exact withDensity_absolutelyContinuous proposal witness.density

theorem EventDensity.no_missing_target_mass {target proposal : Measure Ω} {event missing : Set Ω}
    (witness : EventDensity target proposal event) (absent : proposal missing = 0) :
    target (missing ∩ event) = 0 := by
  rw [← Measure.restrict_apply' witness.event_measurable]
  exact witness.event_local_support absent

theorem EventDensity.expected_weight {target proposal : Measure Ω} {event : Set Ω}
    (witness : EventDensity target proposal event) : (∫ x, witness.weight x ∂proposal) = target.real event := by
  have total := congrArg (fun law : Measure Ω => law univ) witness.exact_restriction
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at total
  unfold EventDensity.weight
  rw [integral_toReal witness.density_measurable.aemeasurable witness.density_finite, ← total]
  rfl

#print axioms EventDensity.weight_measurable
#print axioms EventDensity.event_local_support
#print axioms EventDensity.no_missing_target_mass
#print axioms EventDensity.expected_weight

end GeoLean.Statistics.ImportanceMoment
