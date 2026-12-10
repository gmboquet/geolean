import GeoLean.Statistics.ContinuousRankedProbabilityScore

/-!
# A finite probability law with nonuniform weights

Indices represent occurrences. Equal observations add their masses,
and zero weights contribute nothing. The integrals are finite sums.
-/

namespace GeoLean.Statistics.WeightedFiniteLaw

open MeasureTheory Set
open scoped BigOperators ENNReal
open ContinuousRankedProbabilityScore (distance)

variable {Index : Type*} [Fintype Index]

noncomputable section

def law (weight values : Index → ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (weight i) • Measure.dirac (values i)

theorem probability (weight values : Index → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1) : IsProbabilityMeasure (law weight values) := by
  constructor
  rw [law, Measure.finset_sum_apply _ _ univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]

theorem integrable (weight values : Index → ℝ) (f : ℝ → ℝ) : Integrable f (law weight values) := by
  unfold law
  exact integrable_finset_sum_measure.mpr (fun _ _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

theorem integral_eq_sum (weight values : Index → ℝ) (hw : ∀ i, 0 ≤ weight i) (f : ℝ → ℝ) :
    (∫ x, f x ∂law weight values) = ∑ i, weight i * f (values i) := by
  rw [law, integral_finset_sum_measure]
  · simp only [integral_smul_measure, ENNReal.toReal_ofReal (hw _), integral_dirac, smul_eq_mul]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem positive_probability_eq_sum (weight values : Index → ℝ) (hw : ∀ i, 0 ≤ weight i) :
    (law weight values).real (Ioi 0) = ∑ i, weight i * if 0 < values i then 1 else 0 := by
  have h := integral_eq_sum weight values hw ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)))
  rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one] at h
  exact h.trans (Finset.sum_congr rfl (fun _ _ => by rfl))

theorem mean_abs_difference_eq_sum (weight values : Index → ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hsum : ∑ i, weight i = 1) :
    EnergyScore.pairExpectation distance (law weight values) (law weight values) =
      ∑ i, ∑ j, weight i * weight j * |values i - values j| := by
  letI := probability weight values hw hsum
  have hi := integrable weight values id
  rw [EnergyScore.pairExpectation,
    integral_prod _ (ContinuousRankedProbabilityScore.integrable_distance hi hi),
    integral_eq_sum weight values hw]
  simp_rw [integral_eq_sum weight values hw, Finset.mul_sum, distance, mul_assoc]

end

end GeoLean.Statistics.WeightedFiniteLaw
