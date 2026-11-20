import GeoLean.Proof.Source
namespace GeoLean.AffineFamilyGuards
open MeasureTheory GeoLean.Statistics
open scoped unitInterval
def risk_half_event : Set I := {u | (u : ℝ) ≤ (1/2 : ℝ)}
theorem risk_dependence_blocks_product :
    ¬ UniformBox.unitLaw.real (risk_half_event ∪ risk_half_event) ≤ (1/2 : ℝ)*(1/2) := by
  rw [Set.union_self]
  have h := FailureBudget.unit_threshold (1/2) (by norm_num) (by norm_num)
  have half : UniformBox.unitLaw.real risk_half_event = (1/2 : ℝ) := by
    simpa [risk_half_event] using h
  rw [half]
  norm_num
theorem risk_shared_event_charged_once :
    Risk.Bound UniformBox.unitLaw (risk_half_event ∪ risk_half_event) (1/2 : ℝ) := by
  apply Risk.idempotent
  constructor
  have half : UniformBox.unitLaw.real risk_half_event = (1/2 : ℝ) := by
    simpa [risk_half_event] using FailureBudget.unit_threshold (1/2) (by norm_num) (by norm_num)
  exact le_of_eq half
theorem risk_different_laws_not_coerced {Ω : Type} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] (a b : Set Ω) (p q : ℝ)
    (first : Risk.Bound μ a p) (second : Risk.Bound ν b q) : True := by
  fail_if_success have combined := Risk.union μ first second
  trivial
#print axioms risk_dependence_blocks_product
#print axioms risk_shared_event_charged_once
#print axioms risk_different_laws_not_coerced
end GeoLean.AffineFamilyGuards
