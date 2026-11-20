import GeoLean.Proof.Source
namespace GeoLean.AffineFamilyGuards
open scoped BigOperators
open MeasureTheory GeoLean.Statistics

theorem unsupported_stratum_changes_the_target {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : StratifiedProposal.Partition (ι := Bool) μ) :
    let q : Bool → ℝ := fun b => if b then 0 else 1
    let f : Ω → ℝ := (p.cell true).indicator (fun _ => 1)
    (∫ x, StratifiedProposal.weighted p q f x ∂StratifiedProposal.proposal μ p q) ≠ ∫ x, f x ∂μ := by
  classical
  intro q f
  have zero (x : Ω) : StratifiedProposal.weighted p q f x = 0 := by
    have covered : x ∈ ⋃ b, p.cell b := by rw [p.covers]; trivial
    obtain ⟨b,inside⟩ := Set.mem_iUnion.mp covered
    rw [StratifiedProposal.weighted_on p q f b x inside]
    cases b
    · have outside : x ∉ p.cell true := fun other =>
        Set.disjoint_left.mp (p.disjoint (by decide : false ≠ true)) inside other
      simp [q,f,Set.indicator_of_notMem outside]
    · simp [q]
  rw [integral_congr_ae (Filter.Eventually.of_forall zero),integral_zero]
  have target : (∫ x, f x ∂μ) = p.mass true := by
    simpa [f] using (integral_indicator_one (μ := μ) (p.measurable true)).trans (p.mass_eq true)
  rw [target]
  exact (ne_of_gt (p.positive true)).symm

theorem point_threshold_is_not_a_difference_error (d : GeoLean.Dimension) (origin : String)
    (threshold actual prediction : GeoLean.Scientific.Measures.Value (.point d origin) ℝ)
    (bogus : |actual.value-prediction.value| ≤ threshold.value) : True := by
  fail_if_success have invalid := NumericalEvents.enclosure threshold actual prediction threshold bogus
  trivial

theorem empty_importance_interval_has_no_fixed_member (target : ℝ) :
    ¬ ((3/5 : ℝ) ≤ target ∧ target ≤ (1/100 : ℝ)) := by
  rintro ⟨lower,upper⟩
  linarith

#print axioms unsupported_stratum_changes_the_target
#print axioms point_threshold_is_not_a_difference_error
#print axioms empty_importance_interval_has_no_fixed_member
end GeoLean.AffineFamilyGuards
