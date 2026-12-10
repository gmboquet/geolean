import GeoLean.Statistics.LogisticLaw

/-!
# Log-logistic laws as exponentiated logistic laws

The scale coordinate is `a * exp (t / b)`.  For positive `a` and `b`
this is strictly increasing, so the pushforward is atomless and supported
on the positive half-line.  The CDF is written with real powers, as in
Taillardat et al. (2016), Appendix B(i).
-/

namespace GeoLean.Statistics.LogLogisticLaw

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

/-- The log-scale coordinate of a log-logistic random variable. -/
def coordinate (a b t : ℝ) : ℝ := a * Real.exp (t / b)

/-- The log-logistic law with scale `a` and shape `b`. -/
def law (a b : ℝ) : Measure ℝ := (LogisticLaw.law 0 1).map (coordinate a b)

/-- The printed CDF, extended by zero to the nonpositive half-line. -/
def cdfFunction (a b y : ℝ) : ℝ :=
  if 0 < y then y ^ b / (a ^ b + y ^ b) else 0

theorem coordinate_pos (a b t : ℝ) (ha : 0 < a) : 0 < coordinate a b t :=
  mul_pos ha (Real.exp_pos _)

theorem coordinate_measurable (a b : ℝ) : Measurable (coordinate a b) := by
  unfold coordinate
  fun_prop

theorem coordinate_strictMono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    StrictMono (coordinate a b) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hst hb)) ha

theorem coordinate_injective (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (coordinate a b) :=
  (coordinate_strictMono a b ha hb).injective

instance law_probability (a b : ℝ) : IsProbabilityMeasure (law a b) := by
  letI := LogisticLaw.law_probability 0 1 zero_lt_one
  exact Measure.isProbabilityMeasure_map (coordinate_measurable a b).aemeasurable

theorem law_noAtoms (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : NoAtoms (law a b) := by
  letI := LogisticLaw.law_noAtoms 0 1
  refine ⟨fun y => ?_⟩
  rw [law, Measure.map_apply (coordinate_measurable a b) (measurableSet_singleton y)]
  rcases (coordinate a b ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨t, ht⟩
  · rw [h, measure_empty]
  · have hsub : coordinate a b ⁻¹' {y} ⊆ {t} := by
      intro s hs
      exact Set.mem_singleton_iff.mpr
        (coordinate_injective a b ha hb (hs.trans ht.symm))
    exact measure_mono_null hsub (measure_singleton t)

theorem cdf_at_coordinate (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    cdf (law a b) (coordinate a b t) = Real.sigmoid t := by
  have hpre : coordinate a b ⁻¹' Iic (coordinate a b t) = Iic t := by
    ext s
    exact (coordinate_strictMono a b ha hb).le_iff_le
  rw [cdf, Measure.real, law,
    Measure.map_apply (coordinate_measurable a b) measurableSet_Iic, hpre]
  change cdf (LogisticLaw.law 0 1) t = _
  rw [LogisticLaw.cdf_eq 0 1 zero_lt_one]
  simp [LogisticLaw.cdfFunction, LogisticLaw.standardized]

theorem cdf_of_nonpos (a b : ℝ) (ha : 0 < a) {y : ℝ} (hy : y ≤ 0) :
    cdf (law a b) y = 0 := by
  have hpre : coordinate a b ⁻¹' Iic y = ∅ := by
    ext t
    change coordinate a b t ≤ y ↔ False
    exact iff_false_intro (not_le_of_gt (hy.trans_lt (coordinate_pos a b t ha)))
  rw [cdf, Measure.real, law,
    Measure.map_apply (coordinate_measurable a b) measurableSet_Iic, hpre,
    measure_empty, ENNReal.toReal_zero]

/-- The exponential/sigmoid expression is the rational-power CDF. -/
theorem sigmoid_log_div (a b y : ℝ) (ha : 0 < a) (hy : 0 < y) :
    Real.sigmoid (b * Real.log (y / a)) = y ^ b / (a ^ b + y ^ b) := by
  have haPow : 0 < a ^ b := Real.rpow_pos_of_pos ha b
  have hyPow : 0 < y ^ b := Real.rpow_pos_of_pos hy b
  have haExp : Real.exp (b * Real.log a) = a ^ b := by
    rw [Real.rpow_def_of_pos ha]
    congr 1
    ring
  have hyExp : Real.exp (b * Real.log y) = y ^ b := by
    rw [Real.rpow_def_of_pos hy]
    congr 1
    ring
  have hexp : Real.exp (-(b * Real.log (y / a))) = a ^ b / y ^ b := by
    rw [Real.log_div hy.ne' ha.ne',
      show -(b * (Real.log y - Real.log a)) = b * Real.log a - b * Real.log y by ring,
      Real.exp_sub, haExp, hyExp]
  rw [Real.sigmoid_def, hexp]
  field_simp [hyPow.ne', (add_pos haPow hyPow).ne']
  ring

theorem cdf_of_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) {y : ℝ} (hy : 0 < y) :
    cdf (law a b) y = cdfFunction a b y := by
  have hpre : coordinate a b ⁻¹' Iic y = Iic (b * Real.log (y / a)) := by
    ext t
    change coordinate a b t ≤ y ↔ t ≤ b * Real.log (y / a)
    have hy' : a * Real.exp (Real.log (y / a)) = y := by
      rw [Real.exp_log (div_pos hy ha)]
      field_simp [ha.ne']
    calc
      coordinate a b t ≤ y ↔
          a * Real.exp (t / b) ≤ a * Real.exp (Real.log (y / a)) := by
        rw [hy']
        rfl
      _ ↔ t / b ≤ Real.log (y / a) := by
        rw [mul_le_mul_iff_right₀ ha, Real.exp_le_exp]
      _ ↔ t ≤ b * Real.log (y / a) := by
        constructor
        · intro h
          have h' := (div_le_iff₀ hb).mp h
          simpa only [mul_comm] using h'
        · intro h
          apply (div_le_iff₀ hb).mpr
          simpa only [mul_comm] using h
  rw [cdf, Measure.real, law,
    Measure.map_apply (coordinate_measurable a b) measurableSet_Iic, hpre]
  change cdf (LogisticLaw.law 0 1) (b * Real.log (y / a)) = _
  rw [LogisticLaw.cdf_eq 0 1 zero_lt_one]
  simp only [LogisticLaw.cdfFunction, LogisticLaw.standardized, sub_zero, div_one]
  rw [sigmoid_log_div a b y ha hy]
  simp [cdfFunction, hy]

theorem cdf_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    cdf (law a b) y = cdfFunction a b y := by
  by_cases hy : 0 < y
  · exact cdf_of_pos a b ha hb hy
  · rw [cdf_of_nonpos a b ha (le_of_not_gt hy)]
    simp [cdfFunction, hy]

theorem integrable_id_iff (a b : ℝ) :
    Integrable id (law a b) ↔ Integrable (coordinate a b) (LogisticLaw.law 0 1) := by
  exact integrable_map_measure continuous_id.aestronglyMeasurable
    (coordinate_measurable a b).aemeasurable

theorem first_moment_eq_integral_coordinate (a b : ℝ) :
    (∫ x, x ∂law a b) = ∫ t, coordinate a b t ∂LogisticLaw.law 0 1 := by
  rw [law, integral_map (f := fun x : ℝ => x) (coordinate_measurable a b).aemeasurable
    continuous_id.aestronglyMeasurable]

theorem lower_first_moment_of_nonpos (a b : ℝ) (ha : 0 < a) {y : ℝ} (hy : y ≤ 0) :
    (∫ x in Iic y, x ∂law a b) = 0 := by
  rw [← integral_indicator measurableSet_Iic, law,
    integral_map (f := (Iic y).indicator (fun x : ℝ => x))
      (coordinate_measurable a b).aemeasurable
      (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable]
  have h (t : ℝ) : (Iic y).indicator (fun x : ℝ => x) (coordinate a b t) = 0 :=
    indicator_of_notMem (s := Iic y)
      (show coordinate a b t ∉ Iic y from
        not_le_of_gt (hy.trans_lt (coordinate_pos a b t ha))) _
  simp_rw [h, integral_zero]

end

end GeoLean.Statistics.LogLogisticLaw
