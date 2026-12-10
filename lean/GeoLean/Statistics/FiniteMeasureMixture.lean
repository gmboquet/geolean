import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals of finite probability mixtures

An independent pair of mixture draws has product weights on the ordered
component pairs. The identities apply to unequal component families and
allow components of weight zero.
-/

namespace GeoLean.Statistics.FiniteMeasureMixture

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

variable {α β ι κ : Type*} [MeasurableSpace α] [MeasurableSpace β] [Fintype ι] [Fintype κ]

/-- A finite sum of component measures with nonnegative finite weights. -/
def mixture (w : ι → ℝ≥0) (F : ι → Measure α) : Measure α :=
  ∑ i, (w i : ℝ≥0∞) • F i

theorem isProbability (w : ι → ℝ≥0) (F : ι → Measure α)
    [∀ i, IsProbabilityMeasure (F i)] (hw : ∑ i, w i = 1) :
    IsProbabilityMeasure (mixture w F) := by
  refine ⟨?_⟩
  simp only [mixture, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    mul_one, ← ENNReal.coe_finset_sum, hw, ENNReal.coe_one]

theorem integrable (w : ι → ℝ≥0) (F : ι → Measure α) {g : α → ℝ}
    (hg : ∀ i, Integrable g (F i)) : Integrable g (mixture w F) :=
  integrable_finset_sum_measure.2 fun i _ => (hg i).smul_measure (by simp)

theorem integral_eq (w : ι → ℝ≥0) (F : ι → Measure α) {g : α → ℝ}
    (hg : ∀ i, Integrable g (F i)) :
    (∫ x, g x ∂mixture w F) = ∑ i, (w i : ℝ) * ∫ x, g x ∂F i := by
  rw [mixture, integral_finset_sum_measure fun i _ => (hg i).smul_measure (by simp)]
  simp only [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

theorem prod_eq (w : ι → ℝ≥0) (u : κ → ℝ≥0) (F : ι → Measure α) (G : κ → Measure β)
    [∀ j, SFinite (G j)] :
    (mixture w F).prod (mixture u G) =
      mixture (fun p : ι × κ => w p.1 * u p.2) (fun p => (F p.1).prod (G p.2)) := by
  simp_rw [mixture, ← Measure.sum_fintype, Measure.prod_sum, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ENNReal.coe_mul]

theorem integral_prod_eq (w : ι → ℝ≥0) (u : κ → ℝ≥0) (F : ι → Measure α) (G : κ → Measure β)
    [∀ j, SFinite (G j)] {g : α × β → ℝ} (hg : ∀ i j, Integrable g ((F i).prod (G j))) :
    (∫ p, g p ∂(mixture w F).prod (mixture u G)) =
      ∑ i, ∑ j, ((w i : ℝ) * (u j : ℝ)) * ∫ p, g p ∂(F i).prod (G j) := by
  rw [prod_eq, integral_eq (fun p : ι × κ => w p.1 * u p.2)
    (fun p => (F p.1).prod (G p.2)) (fun p => hg p.1 p.2), Fintype.sum_prod_type]
  simp only [NNReal.coe_mul]

end

end GeoLean.Statistics.FiniteMeasureMixture
