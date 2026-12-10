import GeoLean.Statistics.LeftCensoredRealLaw
import GeoLean.Statistics.LogisticLaw

/-!
# Taillardat et al. (2016), Appendix B(k): square-root point-mass logistic law

An ordinary logistic coordinate is left-censored at zero and then squared.
Thus the nonnegative response has CDF `sigmoid (a + b * sqrt x)` for `x ≥ 0`
and retains an atom of size `sigmoid a` at zero. This is the source's
square-root transformation, not a renormalized continuous truncation.

If the response has unit `u`, then the unsquared logistic coordinate has unit
`u^(1/2)`, `a` is dimensionless, and `b` has unit `u^(-1/2)`.
-/

namespace GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticLaw

open MeasureTheory Set Filter
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

/-- Logistic location corresponding to the affine coordinate `a + b * z`. -/
def location (a b : ℝ) : ℝ := -a / b

/-- Logistic scale corresponding to the affine coordinate `a + b * z`. -/
def scale (_a b : ℝ) : ℝ := 1 / b

/-- Underlying atomless logistic law before censoring and squaring. -/
def baseLaw (a b : ℝ) : Measure ℝ := LogisticLaw.law (location a b) (scale a b)

/-- Nonnegative unsquared coordinate, with all lower mass retained at zero. -/
def censoredLaw (a b : ℝ) : Measure ℝ := LeftCensoredRealLaw.law (baseLaw a b) 0

/-- Appendix B(k) response law: the square of the zero-censored logistic coordinate. -/
def law (a b : ℝ) : Measure ℝ := (censoredLaw a b).map (fun z : ℝ => z ^ 2)

/-- Printed CDF extended by zero to negative thresholds. -/
def referenceCDF (a b x : ℝ) : ℝ :=
  if 0 ≤ x then Real.sigmoid (a + b * Real.sqrt x) else 0

theorem scale_pos (a b : ℝ) (hb : 0 < b) : 0 < scale a b := one_div_pos.mpr hb

theorem standardized_eq (a b z : ℝ) (hb : 0 < b) :
    LogisticLaw.standardized (location a b) (scale a b) z = a + b * z := by
  simp only [LogisticLaw.standardized, location, scale]
  field_simp [hb.ne']
  ring

instance baseLaw_probability (a b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (baseLaw a b) :=
  LogisticLaw.law_probability (location a b) (scale a b) (scale_pos a b hb)

instance censoredLaw_probability (a b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (censoredLaw a b) := by
  letI := baseLaw_probability a b hb
  exact LeftCensoredRealLaw.law_probability (baseLaw a b) 0

instance law_probability (a b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (law a b) := by
  letI := censoredLaw_probability a b hb
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem baseLaw_cdf (a b z : ℝ) (hb : 0 < b) :
    cdf (baseLaw a b) z = Real.sigmoid (a + b * z) := by
  rw [baseLaw, LogisticLaw.cdf_eq (location a b) (scale a b) (scale_pos a b hb) z,
    LogisticLaw.cdfFunction, standardized_eq a b z hb]

theorem censoredLaw_nonneg_ae (a b : ℝ) : ∀ᵐ z ∂censoredLaw a b, 0 ≤ z := by
  rw [censoredLaw, LeftCensoredRealLaw.law,
    ae_map_iff (LeftCensoredRealLaw.coordinate_measurable 0).aemeasurable measurableSet_Ici]
  exact ae_of_all _ fun z => le_max_left 0 (z + 0)

theorem sqrt_map (a b : ℝ) : (law a b).map Real.sqrt = censoredLaw a b := by
  have he : (Real.sqrt ∘ fun z : ℝ => z ^ 2) =ᵐ[censoredLaw a b] id := by
    filter_upwards [censoredLaw_nonneg_ae a b] with z hz
    exact Real.sqrt_sq hz
  rw [law, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_congr he, Measure.map_id]

theorem cdf_of_nonneg (a b x : ℝ) (hb : 0 < b) (hx : 0 ≤ x) :
    cdf (law a b) x = Real.sigmoid (a + b * Real.sqrt x) := by
  have he : (fun z : ℝ => z ^ 2) ⁻¹' Iic x =ᵐ[censoredLaw a b] Iic (Real.sqrt x) := by
    filter_upwards [censoredLaw_nonneg_ae a b] with z hz
    change (z ^ 2 ≤ x) = (z ≤ Real.sqrt x)
    rw [← sq_le_sq₀ hz (Real.sqrt_nonneg x), Real.sq_sqrt hx]
  rw [cdf, Measure.real, law, Measure.map_apply ((by fun_prop : Measurable (fun z : ℝ => z ^ 2))) measurableSet_Iic,
    measure_congr he]
  change cdf (censoredLaw a b) (Real.sqrt x) = _
  rw [censoredLaw,
    LeftCensoredRealLaw.cdf_of_nonneg (baseLaw a b) 0 (Real.sqrt x) (Real.sqrt_nonneg x),
    sub_zero, baseLaw_cdf a b (Real.sqrt x) hb]

theorem cdf_of_neg (a b x : ℝ) (hx : x < 0) : cdf (law a b) x = 0 := by
  have he : (fun z : ℝ => z ^ 2) ⁻¹' Iic x = ∅ := by
    ext z
    change (z ^ 2 ≤ x) ↔ False
    exact iff_false_intro fun h => (not_le_of_gt hx) ((sq_nonneg z).trans h)
  rw [cdf, Measure.real, law, Measure.map_apply ((by fun_prop : Measurable (fun z : ℝ => z ^ 2))) measurableSet_Iic, he]
  simp

theorem cdf_eq_referenceCDF (a b x : ℝ) (hb : 0 < b) :
    cdf (law a b) x = referenceCDF a b x := by
  by_cases hx : 0 ≤ x
  · rw [referenceCDF, if_pos hx, cdf_of_nonneg a b x hb hx]
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [referenceCDF, if_neg hx, cdf_of_neg a b x hx']

/-- The zero atom is exactly the source's `F(0) = sigmoid a`. -/
theorem mass_at_zero (a b : ℝ) (hb : 0 < b) : (law a b).real {0} = Real.sigmoid a := by
  have he : (fun z : ℝ => z ^ 2) ⁻¹' {0} = {0} := by
    ext z
    simp
  rw [Measure.real, law,
    Measure.map_apply (by fun_prop : Measurable (fun z : ℝ => z ^ 2)) (measurableSet_singleton 0), he]
  change (censoredLaw a b).real {0} = _
  rw [censoredLaw, LeftCensoredRealLaw.mass_at_zero]
  simpa using baseLaw_cdf a b 0 hb

theorem mass_at_zero_pos (a b : ℝ) (hb : 0 < b) : 0 < (law a b).real {0} := by
  rw [mass_at_zero a b hb]
  exact Real.sigmoid_pos a

theorem mass_at_zero_eq_cdf (a b : ℝ) (hb : 0 < b) :
    (law a b).real {0} = cdf (law a b) 0 := by
  rw [mass_at_zero a b hb, cdf_of_nonneg a b 0 hb (le_refl 0)]
  simp

end

end GeoLean.Statistics.Taillardat2016SquareRootPointMassLogisticLaw
