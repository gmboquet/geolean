import GeoLean.Statistics.GaussianUpperSecondMoment

/-!
# Squaring an upper-truncated Gaussian

On the nonnegative half-line, squaring preserves order and is inverted
by the square root. The associated measure retains atomlessness.
-/

namespace GeoLean.Statistics.SquaredTruncatedGaussianLaw

open MeasureTheory Set Filter
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)
open scoped NNReal

noncomputable section

def law (m : ℝ) (v : ℝ≥0) (a : ℝ) : Measure ℝ :=
  (TruncatedGaussianLaw.law m v a).map (fun x : ℝ => x ^ 2)

theorem law_probability (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    IsProbabilityMeasure (law m v a) := by
  letI := TruncatedGaussianLaw.law_probability m v hv a
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem law_noAtoms (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    NoAtoms (law m v a) := by
  let F := TruncatedGaussianLaw.law m v a
  letI : NoAtoms F := TruncatedGaussianLaw.law_noAtoms m v hv a
  refine ⟨fun y => ?_⟩
  change (F.map (fun x : ℝ => x ^ 2)) {y} = 0
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  by_cases hy : 0 ≤ y
  · have hsub : (fun x : ℝ => x ^ 2) ⁻¹' {y} ⊆ {√y} ∪ {-√y} := by
      intro x hx
      change x ^ 2 = y at hx
      have h := sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (Real.sq_sqrt hy).symm)
      simpa only [mem_union, mem_singleton_iff] using h
    apply measure_mono_null hsub
    apply measure_union_null <;> exact measure_singleton _
  · have hempty : (fun x : ℝ => x ^ 2) ⁻¹' {y} = ∅ := by
      ext x
      change x ^ 2 = y ↔ False
      exact iff_false_intro (fun h => hy (h ▸ sq_nonneg x))
    rw [hempty, measure_empty]

private theorem support_nonneg (m : ℝ) (v : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ x ∂TruncatedGaussianLaw.law m v a, 0 ≤ x := by
  filter_upwards [ae_cond_mem (μ := gaussianReal m v) (s := Ioi a) measurableSet_Ioi] with x hx
  exact ha.trans hx.le

theorem sqrt_map (m : ℝ) (v : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    (law m v a).map Real.sqrt = TruncatedGaussianLaw.law m v a := by
  have he : (Real.sqrt ∘ fun x : ℝ => x ^ 2) =ᵐ[TruncatedGaussianLaw.law m v a] id := by
    filter_upwards [support_nonneg m v ha] with x hx
    exact Real.sqrt_sq hx
  rw [law, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_congr he, Measure.map_id]

theorem cdf_eq_sqrt (m : ℝ) (v : ℝ≥0) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    cdf (law m v a) y = cdf (TruncatedGaussianLaw.law m v a) (√y) := by
  have he : (fun x : ℝ => x ^ 2) ⁻¹' Iic y =ᵐ[TruncatedGaussianLaw.law m v a] Iic (√y) := by
    filter_upwards [support_nonneg m v ha] with x hx
    change (x ^ 2 ≤ y) = (x ≤ √y)
    rw [← sq_le_sq₀ hx (Real.sqrt_nonneg y), Real.sq_sqrt hy]
  rw [cdf, cdf, Measure.real, Measure.real, law,
    Measure.map_apply (by fun_prop) measurableSet_Iic, measure_congr he]

theorem integrable_id (m a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Integrable id (law m v a) :=
  (integrable_map_measure continuous_id.aestronglyMeasurable (by fun_prop)).2
    (GaussianUpperSecondMoment.conditional_integrable_sq m a v hv)

theorem upper_first_moment (m : ℝ) (v : ℝ≥0) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    (∫ x in Ioi y, x ∂law m v a) =
      ∫ x in Ioi (√y), x ^ 2 ∂TruncatedGaussianLaw.law m v a := by
  have he : (fun x : ℝ => x ^ 2) ⁻¹' Ioi y =ᵐ[TruncatedGaussianLaw.law m v a] Ioi (√y) := by
    filter_upwards [support_nonneg m v ha] with x hx
    change (y < x ^ 2) = (√y < x)
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg y) hx, Real.sq_sqrt hy]
  rw [law, setIntegral_map (f := fun x : ℝ => x) measurableSet_Ioi
    continuous_id.aestronglyMeasurable (by fun_prop), setIntegral_congr_set he]

end

end GeoLean.Statistics.SquaredTruncatedGaussianLaw
