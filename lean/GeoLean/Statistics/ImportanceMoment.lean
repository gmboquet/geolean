import GeoLean.Statistics.Importance
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Variance

/-! Event-local importance weighting with a finite moment instead of a uniform bound. -/
namespace GeoLean.Statistics.ImportanceMoment

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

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

noncomputable def EventDensity.draw {target proposal : Measure Ω} {event : Set Ω}
    (witness : EventDensity target proposal event) {n : ℕ}
    (i : Fin n) (sample : Fin n → Ω) : ℝ :=
  witness.weight (sample i)

theorem EventDensity.draw_memLp {target proposal : Measure Ω} [IsProbabilityMeasure proposal] {event : Set Ω}
    (witness : EventDensity target proposal event) (square : MemLp witness.weight 2 proposal)
    {n : ℕ} (i : Fin n) : MemLp (witness.draw i) 2 (Importance.samples proposal n) :=
  square.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => proposal) i)

theorem EventDensity.draw_variance {target proposal : Measure Ω} [IsProbabilityMeasure proposal] {event : Set Ω}
    (witness : EventDensity target proposal event) {n : ℕ} (i : Fin n) :
    variance (witness.draw i) (Importance.samples proposal n) = variance witness.weight proposal :=
  (measurePreserving_eval (fun _ : Fin n => proposal) i).variance_fun_comp witness.weight_measurable.aemeasurable

theorem EventDensity.draw_expectation {target proposal : Measure Ω} [IsProbabilityMeasure proposal] {event : Set Ω}
    (witness : EventDensity target proposal event) {n : ℕ} (i : Fin n) :
    (∫ sample, witness.draw i sample ∂Importance.samples proposal n) = target.real event := by
  let μ := Importance.samples proposal n
  have preserving : MeasurePreserving (fun sample : Fin n → Ω => sample i) μ proposal :=
    measurePreserving_eval _ i
  have expectation := integral_map (μ := μ) preserving.measurable.aemeasurable
    witness.weight_measurable.aestronglyMeasurable
  rw [preserving.map_eq, witness.expected_weight] at expectation
  exact expectation.symm

theorem EventDensity.draw_independent {target proposal : Measure Ω} [IsProbabilityMeasure proposal] {event : Set Ω}
    (witness : EventDensity target proposal event) (n : ℕ) :
    iIndepFun (fun i : Fin n => witness.draw i) (Importance.samples proposal n) :=
  iIndepFun_pi (μ := fun _ : Fin n => proposal) (X := fun _ => witness.weight)
    (fun _ => witness.weight_measurable.aemeasurable)

noncomputable def EventDensity.sampleMean {target proposal : Measure Ω} {event : Set Ω}
    (witness : EventDensity target proposal event) (n : ℕ) : (Fin n → Ω) → ℝ :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, witness.draw i

theorem EventDensity.mean_value {target proposal : Measure Ω} {event : Set Ω}
    (witness : EventDensity target proposal event) (n : ℕ) (sample : Fin n → Ω) :
    witness.sampleMean n sample = (∑ i, witness.draw i sample) / (n : ℝ) := by
  simp only [EventDensity.sampleMean, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem EventDensity.mean_memLp {target proposal : Measure Ω} [IsProbabilityMeasure proposal] {event : Set Ω}
    (witness : EventDensity target proposal event) (square : MemLp witness.weight 2 proposal) (n : ℕ) :
    MemLp (witness.sampleMean n) 2 (Importance.samples proposal n) :=
  (memLp_finset_sum' Finset.univ (fun i _ => witness.draw_memLp square (i : Fin n))).const_smul _

theorem EventDensity.mean_expectation {target proposal : Measure Ω} [IsProbabilityMeasure proposal] {event : Set Ω}
    (witness : EventDensity target proposal event) (square : MemLp witness.weight 2 proposal)
    {n : ℕ} (positive : 0 < n) :
    (∫ sample, witness.sampleMean n sample ∂Importance.samples proposal n) = target.real event := by
  have countNonzero : (n : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  simp only [EventDensity.sampleMean, Pi.smul_apply, Finset.sum_apply]
  rw [integral_smul, integral_finset_sum Finset.univ (fun i _ => (witness.draw_memLp square i).integrable (by norm_num))]
  simp_rw [witness.draw_expectation, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ countNonzero, one_mul]

theorem EventDensity.mean_variance {target proposal : Measure Ω} [IsProbabilityMeasure proposal] {event : Set Ω}
    (witness : EventDensity target proposal event) (square : MemLp witness.weight 2 proposal)
    {n : ℕ} (positive : 0 < n) :
    variance (witness.sampleMean n) (Importance.samples proposal n) =
      variance witness.weight proposal / (n : ℝ) := by
  have countNonzero : (n : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have summed := IndepFun.variance_sum (s := (Finset.univ : Finset (Fin n)))
    (X := fun i => witness.draw i) (fun i _ => witness.draw_memLp square i)
    (fun _ _ _ _ different => (witness.draw_independent n).indepFun different)
  rw [EventDensity.sampleMean, variance_smul, summed]
  simp_rw [witness.draw_variance, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [countNonzero]

#print axioms EventDensity.weight_measurable
#print axioms EventDensity.event_local_support
#print axioms EventDensity.no_missing_target_mass
#print axioms EventDensity.expected_weight
#print axioms EventDensity.draw_memLp
#print axioms EventDensity.draw_variance
#print axioms EventDensity.draw_expectation
#print axioms EventDensity.draw_independent
#print axioms EventDensity.mean_value
#print axioms EventDensity.mean_memLp
#print axioms EventDensity.mean_expectation
#print axioms EventDensity.mean_variance

end GeoLean.Statistics.ImportanceMoment
