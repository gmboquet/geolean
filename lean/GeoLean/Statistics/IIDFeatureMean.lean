import GeoLean.Statistics.FiniteEnsembleRisk
import Mathlib.Probability.Independence.Basic

/-!
# Sampling uncertainty of a finite feature mean

Under the product law, the sample mean of a square-integrable feature
has the population feature mean and variance divided by sample size.
The deviation bound applies to arbitrary real features of the draws.
-/

namespace GeoLean.Statistics.IIDFeatureMean

open MeasureTheory ProbabilityTheory
open GeoLean.Statistics.FiniteEnsembleRisk
open scoped BigOperators

noncomputable section

variable {Member X : Type*} [Fintype Member] [Nonempty Member] [MeasurableSpace X]

def draws (law : Measure X) : Measure (Member → X) :=
  Measure.pi (fun _ => law)

instance (law : Measure X) [IsProbabilityMeasure law] :
    IsProbabilityMeasure (draws (Member := Member) law) := by
  unfold draws
  infer_instance

theorem feature_mean_moments (law : Measure X) [IsProbabilityMeasure law]
    (feature : X → ℝ) (measured : Measurable feature) (square : MemLp feature 2 law) :
    let P := draws (Member := Member) law
    let statistic := sampleMean (fun i (sample : Member → X) => feature (sample i))
    MemLp statistic 2 P ∧
      (∫ sample, statistic sample ∂P) = (∫ x, feature x ∂law) ∧
      variance statistic P = variance feature law / (Fintype.card Member : ℝ) := by
  let pair := fun i (sample : Member → X) => feature (sample i)
  have preserve (i : Member) :
      MeasurePreserving (fun sample : Member → X => sample i) (draws law) law :=
    measurePreserving_eval (fun _ : Member => law) i
  have lp (i : Member) : MemLp (pair i) 2 (draws law) :=
    square.comp_measurePreserving (preserve i)
  have expected (i : Member) :
      (∫ s, pair i s ∂draws law) = (∫ x, feature x ∂law) := by
    have mapped := integral_map (μ := draws (Member := Member) law)
      (preserve i).measurable.aemeasurable measured.aestronglyMeasurable
    rw [(preserve i).map_eq] at mapped
    exact mapped.symm
  have spread (i : Member) : variance (pair i) (draws law) = variance feature law :=
    (preserve i).variance_fun_comp measured.aemeasurable
  have joint : iIndepFun pair (draws law) :=
    iIndepFun_pi (μ := fun _ : Member => law) (X := fun _ => feature)
      (fun _ => measured.aemeasurable)
  exact ⟨sampleMean_memLp lp, expected_sampleMean lp expected,
    variance_sampleMean_independent lp spread (fun _ _ hij => joint.indepFun hij)⟩

theorem feature_mean_deviation (law : Measure X) [IsProbabilityMeasure law]
    (feature : X → ℝ) (measured : Measurable feature) (square : MemLp feature 2 law)
    {radius : ℝ} (hr : 0 < radius) :
    (draws law).real {s : Member → X |
      radius ≤ |sampleMean (fun i t => feature (t i)) s - (∫ x, feature x ∂law)|} ≤
      variance feature law / ((Fintype.card Member : ℝ) * radius ^ 2) := by
  obtain ⟨lp, expected, spread⟩ := feature_mean_moments (Member := Member) law feature measured square
  have tail := meas_ge_le_variance_div_sq lp hr
  rw [expected, spread, div_div] at tail
  have nonnegative : 0 ≤ variance feature law / ((Fintype.card Member : ℝ) * radius ^ 2) :=
    div_nonneg (variance_nonneg _ _) (by positivity)
  simpa only [Measure.real, ENNReal.toReal_ofReal nonnegative] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top tail

end

end GeoLean.Statistics.IIDFeatureMean
