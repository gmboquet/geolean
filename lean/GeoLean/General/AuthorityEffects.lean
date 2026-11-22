import GeoLean.General.ScientificTypes
import GeoLean.Analysis

namespace GeoLean.General

inductive PredicateClass where
  | logical | numerical | statistical | report | physical
  deriving DecidableEq

inductive Effect where
  | invariant | weakened
  deriving DecidableEq

/-- Authority effects are explicit for every admitted predicate class. -/
structure AuthorityEffects where
  effect : PredicateClass → Effect

structure ScientificTransport where
  sourceAuthority : Authority
  destinationAuthority : Authority
  sourceLaw : String
  destinationLaw : String
  sourceWorld : String
  destinationWorld : String
  sourceConditioning : String
  destinationConditioning : String
  sourceFailure : ℝ
  destinationFailure : ℝ
  law_preserved : sourceLaw = destinationLaw
  world_preserved : sourceWorld = destinationWorld
  conditioning_preserved : sourceConditioning = destinationConditioning
  failure_preserved : sourceFailure ≤ destinationFailure
  effects : AuthorityEffects

/-- Empirical evidence is not a mathematical authority source. -/
def noEmpiricalPromotion (source destination : Authority) : Prop :=
  source = .empirical → destination ≠ .mathematical

structure ConservativeTransport (transport : ScientificTransport) where
  no_promotion : noEmpiricalPromotion transport.sourceAuthority transport.destinationAuthority

theorem empirical_cut_cannot_create_mathematical_authority
    (transport : ScientificTransport) (conservative : ConservativeTransport transport)
    (empirical : transport.sourceAuthority = .empirical) :
    transport.destinationAuthority ≠ .mathematical :=
  conservative.no_promotion empirical

inductive MilestoneRole where
  | forecastIssue | inputAvailability | targetAvailability | ignition | assayAvailability
  deriving DecidableEq

/-- A supplied forward clock provides the meaning of each original rational coordinate. -/
structure ClockedMilestone (role : MilestoneRole) where
  source : SourceIndex
  clock : SourceIndex
  coordinate : ℚ
  deriving DecidableEq

def ForecastChronologyAdmissible (issue : ClockedMilestone .forecastIssue)
    (input : ClockedMilestone .inputAvailability) (target : ClockedMilestone .targetAvailability) : Prop :=
  issue.clock = input.clock ∧ issue.clock = target.clock ∧
    input.coordinate ≤ issue.coordinate ∧ issue.coordinate < target.coordinate

instance (issue : ClockedMilestone .forecastIssue)
    (input : ClockedMilestone .inputAvailability) (target : ClockedMilestone .targetAvailability) :
    Decidable (ForecastChronologyAdmissible issue input target) := by
  unfold ForecastChronologyAdmissible
  infer_instance

structure ForecastChronology where
  issue : ClockedMilestone .forecastIssue
  input : ClockedMilestone .inputAvailability
  target : ClockedMilestone .targetAvailability
  admitted : ForecastChronologyAdmissible issue input target

/-- Admit the three original milestones by their exact common clock and availability order. -/
def ForecastChronology.check (issue : ClockedMilestone .forecastIssue)
    (input : ClockedMilestone .inputAvailability) (target : ClockedMilestone .targetAvailability) :
    Option ForecastChronology :=
  if admitted : ForecastChronologyAdmissible issue input target then
    some ⟨issue, input, target, admitted⟩
  else none

theorem ForecastChronology.check_accepts {issue input target} :
    (check issue input target).isSome = true ↔ ForecastChronologyAdmissible issue input target := by
  unfold check
  split <;> simp_all

theorem ForecastChronology.check_source {issue input target result}
    (accepted : check issue input target = some result) :
    result.issue = issue ∧ result.input = input ∧ result.target = target ∧
      issue.clock = input.clock ∧ issue.clock = target.clock ∧
      input.coordinate ≤ issue.coordinate ∧ issue.coordinate < target.coordinate ∧
      input.coordinate < target.coordinate := by
  unfold check at accepted
  split at accepted
  · rename_i admitted
    cases accepted
    exact ⟨rfl, rfl, rfl, admitted.1, admitted.2.1, admitted.2.2.1,
      admitted.2.2.2, lt_of_le_of_lt admitted.2.2.1 admitted.2.2.2⟩
  · contradiction

structure IdentifiedSet (Value : Type*) where
  values : Value → Prop
  nonempty : ∃ value, values value

inductive Identification (Value : Type*) where
  | unresolved
  | partiallyIdentified (set : IdentifiedSet Value)
  | point (value : Value) (theoremWarrant : String)

structure ObservationalCausalPoint (Value : Type*) where
  identification : Identification Value
  interventionWarrant : String
  designWarrant : String
  point : ∃ value theoremWarrant, identification = .point value theoremWarrant

/-- A causal point conclusion carries an actual point-identification witness,
not merely a successful observational fit. -/
theorem causal_point_is_identified {Value : Type*} (causal : ObservationalCausalPoint Value) :
    ∃ value theoremWarrant, causal.identification = .point value theoremWarrant :=
  causal.point

#print axioms empirical_cut_cannot_create_mathematical_authority
#print axioms causal_point_is_identified
#print axioms ForecastChronology.check_accepts
#print axioms ForecastChronology.check_source

end GeoLean.General
