import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Normalized attention and linear readouts in production forecasting -/

namespace GeoLean.Statistics.ProductionForecastConstraints

section Attention

variable {Index : Type*} [Fintype Index]

noncomputable def attentionWeight (score : Index → ℝ) (i : Index) : ℝ :=
  Real.exp (score i) / ∑ j, Real.exp (score j)

theorem attention_denominator_pos [Nonempty Index] (score : Index → ℝ) :
    0 < ∑ i, Real.exp (score i) :=
  Finset.sum_pos (fun i _ => Real.exp_pos (score i)) Finset.univ_nonempty

theorem attention_weight_pos [Nonempty Index] (score : Index → ℝ) (i : Index) :
    0 < attentionWeight score i :=
  div_pos (Real.exp_pos _) (attention_denominator_pos score)

theorem attention_weights_sum_one [Nonempty Index] (score : Index → ℝ) :
    ∑ i, attentionWeight score i = 1 := by
  simp only [attentionWeight, ← Finset.sum_div]
  exact div_self (attention_denominator_pos score).ne'

/-- Equation (7), for a single coordinate of the context vector. -/
theorem attention_context_bounds [Nonempty Index] (score value : Index → ℝ)
    (lower upper : ℝ) (inRange : ∀ i, lower ≤ value i ∧ value i ≤ upper) :
    lower ≤ (∑ i, attentionWeight score i * value i) ∧
      (∑ i, attentionWeight score i * value i) ≤ upper := by
  have weightedBound (coordinate : ℝ) :
      (∑ i, attentionWeight score i * coordinate) = coordinate := by
    rw [← Finset.sum_mul, attention_weights_sum_one, one_mul]
  constructor
  · rw [← weightedBound lower]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (inRange i).1 (attention_weight_pos score i).le
  · rw [← weightedBound upper]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (inRange i).2 (attention_weight_pos score i).le

/-- Any nonzero fused feature allows a choice of linear output weights that
    gives a negative result, even when the context used normalized attention.
    This is an architectural counterexample for §2.4, independent of the
    learned checkpoints or the Volve observations. -/
theorem linear_readout_can_be_negative (feature : Index → ℝ) (active : Index)
    (nonzero : feature active ≠ 0) :
    ∃ coefficient : Index → ℝ, ∑ i, coefficient i * feature i = -1 := by
  classical
  refine ⟨fun i => if i = active then -(feature active)⁻¹ else 0, ?_⟩
  simp [ite_mul, nonzero]

end Attention

#print axioms attention_weight_pos
#print axioms attention_weights_sum_one
#print axioms attention_context_bounds
#print axioms linear_readout_can_be_negative

end GeoLean.Statistics.ProductionForecastConstraints

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- Volve §§2.3–2.5. A z-score inverse transform does not restore positivity:
a nonzero fused feature admits readout weights giving a *physical-unit*
prediction of minus one standard deviation at any given mean and scale. -/
theorem volve_affine_decode_negative {Index : Type*} [Fintype Index]
    (feature : Index → ℝ) (active : Index) (present : feature active ≠ 0)
    (mean scale : ℝ) (positiveScale : 0 < scale) :
    ∃ weights : Index → ℝ,
      mean + scale * (∑ i, weights i * feature i) = -scale := by
  classical
  refine ⟨fun i => if i = active then (-mean / scale - 1) / feature active else 0, ?_⟩
  simp [ite_mul, present]
  field_simp [positiveScale.ne']
  ring

#print axioms volve_affine_decode_negative

end GeoLean.Statistics.XiaoLearningDerivations
