import GeoLean.Statistics.ContinuousRankedProbabilityScore
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logistic laws with location and positive scale

The normalized density is the derivative of the sigmoid CDF.  Improper
fundamental-theorem arguments give both half-line integrals and hence the
probability law and its explicit CDF on the whole real line.
-/

namespace GeoLean.Statistics.LogisticLaw

open MeasureTheory Set Filter
open ContinuousRankedProbabilityScore (cdf)
open scoped Topology

noncomputable section

/-- The standardized observation coordinate. -/
def standardized (μ s x : ℝ) : ℝ := (x - μ) / s

/-- The standard logistic CDF in standardized coordinates. -/
def cdfFunction (μ s x : ℝ) : ℝ := Real.sigmoid (standardized μ s x)

/-- The normalized real logistic density, including its inverse-scale factor. -/
def density (μ s x : ℝ) : ℝ :=
  cdfFunction μ s x * (1 - cdfFunction μ s x) / s

/-- The logistic law with location `μ` and scale `s`. -/
def law (μ s : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density μ s x))

/-- The softplus primitive used for the squared-CDF tails. -/
def softplus (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

theorem softplus_hasDerivAt (z : ℝ) : HasDerivAt softplus (Real.sigmoid z) z := by
  have h := ((Real.hasDerivAt_exp z).const_add 1).log (by positivity)
  convert h using 1
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp [Real.exp_ne_zero z]
  ring

theorem softplus_neg (z : ℝ) : softplus (-z) = softplus z - z := by
  have h : 1 + Real.exp (-z) = (1 + Real.exp z) / Real.exp z := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero z]
    ring
  rw [softplus, softplus, h, Real.log_div (by positivity) (Real.exp_ne_zero z), Real.log_exp]

theorem softplus_tendsto_atBot : Tendsto softplus atBot (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.const_add 1).log (by norm_num : (1 : ℝ) + 0 ≠ 0)
  simpa [softplus] using h

instance law_noAtoms (μ s : ℝ) : NoAtoms (law μ s) :=
  MeasureTheory.noAtoms_withDensity _

theorem standardized_hasDerivAt (μ s : ℝ) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (standardized μ s) (1 / s) x := by
  convert ((hasDerivAt_id x).sub_const μ).div_const s using 1 <;> simp [standardized]

theorem cdfFunction_hasDerivAt (μ s : ℝ) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (cdfFunction μ s) (density μ s x) x := by
  have h := (Real.hasDerivAt_sigmoid (standardized μ s x)).comp x
    (standardized_hasDerivAt μ s hs x)
  convert h using 1
  simp only [cdfFunction, density]
  field_simp [hs.ne']

theorem cdfFunction_nonneg (μ s x : ℝ) : 0 ≤ cdfFunction μ s x :=
  Real.sigmoid_nonneg _

theorem cdfFunction_lt_one (μ s x : ℝ) : cdfFunction μ s x < 1 :=
  Real.sigmoid_lt_one _

theorem density_nonneg (μ s : ℝ) (hs : 0 < s) (x : ℝ) : 0 ≤ density μ s x := by
  exact div_nonneg
    (mul_nonneg (cdfFunction_nonneg μ s x) (sub_nonneg.mpr (cdfFunction_lt_one μ s x).le)) hs.le

theorem density_measurable (μ s : ℝ) : Measurable (density μ s) := by
  unfold density cdfFunction standardized
  fun_prop

private theorem standardized_tendsto_atTop (μ s : ℝ) (hs : 0 < s) :
    Tendsto (standardized μ s) atTop atTop := by
  simpa only [standardized, sub_eq_add_neg] using
    (tendsto_atTop_add_const_right atTop (-μ) tendsto_id).atTop_div_const hs

private theorem standardized_tendsto_atBot (μ s : ℝ) (hs : 0 < s) :
    Tendsto (standardized μ s) atBot atBot := by
  simpa only [standardized, sub_eq_add_neg] using
    (tendsto_atBot_add_const_right atBot (-μ) tendsto_id).atBot_div_const hs

theorem cdfFunction_tendsto_atTop (μ s : ℝ) (hs : 0 < s) :
    Tendsto (cdfFunction μ s) atTop (𝓝 1) := by
  exact Real.tendsto_sigmoid_atTop.comp (standardized_tendsto_atTop μ s hs)

theorem cdfFunction_tendsto_atBot (μ s : ℝ) (hs : 0 < s) :
    Tendsto (cdfFunction μ s) atBot (𝓝 0) := by
  exact Real.tendsto_sigmoid_atBot.comp (standardized_tendsto_atBot μ s hs)

set_option maxHeartbeats 800000 in
theorem density_integrableOn_Iic (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    IntegrableOn (density μ s) (Iic y) := by
  have hd (x : ℝ) : HasDerivAt (fun z => -cdfFunction μ s (-z)) (density μ s (-x)) x := by
    have h := (cdfFunction_hasDerivAt μ s hs (-x)).comp x (hasDerivAt_neg' x)
    convert h.neg using 1 <;> simp
  have hl : Tendsto (fun z => -cdfFunction μ s (-z)) atTop (𝓝 0) := by
    have h := (cdfFunction_tendsto_atBot μ s hs).comp tendsto_neg_atTop_atBot
    simpa using h.neg
  have hi : IntegrableOn (fun z => density μ s (-z)) (Ioi (-y)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x)
      (fun x _ => density_nonneg μ s hs (-x)) hl
  have hi' : IntegrableOn (fun z => density μ s (-z)) (Ici (-y)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hi
  simpa only [neg_neg] using hi'.comp_neg_Iic

theorem density_integrableOn_Ioi (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    IntegrableOn (density μ s) (Ioi y) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ => cdfFunction_hasDerivAt μ s hs x)
    (fun x _ => density_nonneg μ s hs x)
  exact cdfFunction_tendsto_atTop μ s hs

theorem density_integrable (μ s : ℝ) (hs : 0 < s) : Integrable (density μ s) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact integrableOn_union.mpr ⟨density_integrableOn_Iic μ s hs μ,
    density_integrableOn_Ioi μ s hs μ⟩

theorem integral_Iic_density (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Iic y, density μ s x) = cdfFunction μ s y := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ => cdfFunction_hasDerivAt μ s hs x)
    (density_integrableOn_Iic μ s hs y) (cdfFunction_tendsto_atBot μ s hs), sub_zero]

theorem integral_Ioi_density (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Ioi y, density μ s x) = 1 - cdfFunction μ s y := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => cdfFunction_hasDerivAt μ s hs x)
    (density_integrableOn_Ioi μ s hs y) (cdfFunction_tendsto_atTop μ s hs)]

theorem integral_density_eq_one (μ s : ℝ) (hs : 0 < s) :
    (∫ x, density μ s x) = 1 := by
  have h := integral_add_compl (s := Iic (μ : ℝ)) measurableSet_Iic
    (density_integrable μ s hs)
  rw [compl_Iic, integral_Iic_density μ s hs μ, integral_Ioi_density μ s hs μ] at h
  have hz : standardized μ s μ = 0 := by simp [standardized, hs.ne']
  rw [cdfFunction, hz, Real.sigmoid_zero] at h
  norm_num at h ⊢
  exact h.symm

instance law_probability (μ s : ℝ) (hs : 0 < s) : IsProbabilityMeasure (law μ s) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable μ s hs)
      (ae_of_all _ (density_nonneg μ s hs)), integral_density_eq_one μ s hs]
  simp

theorem probability (μ s : ℝ) (hs : 0 < s) : IsProbabilityMeasure (law μ s) :=
  law_probability μ s hs

theorem setIntegral_density (μ s : ℝ) (hs : 0 < s) (g : ℝ → ℝ)
    {t : Set ℝ} (ht : MeasurableSet t) :
    (∫ x in t, g x ∂law μ s) = ∫ x in t, density μ s x * g x := by
  have hm : Measurable (fun x => ENNReal.ofReal (density μ s x)) :=
    (density_measurable μ s).ennreal_ofReal
  change (∫ x in t, g x ∂volume.withDensity (fun x => ENNReal.ofReal (density μ s x))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top (r := density μ s x))) g ht]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg μ s hs _), smul_eq_mul]

theorem integral_density (μ s : ℝ) (hs : 0 < s) (g : ℝ → ℝ) :
    (∫ x, g x ∂law μ s) = ∫ x, density μ s x * g x := by
  have h := setIntegral_density μ s hs g MeasurableSet.univ
  rwa [setIntegral_univ, setIntegral_univ] at h

theorem integrable_iff_density (μ s : ℝ) (hs : 0 < s) (g : ℝ → ℝ) :
    Integrable g (law μ s) ↔ Integrable (fun x => density μ s x * g x) := by
  have hm : Measurable (fun x => ENNReal.ofReal (density μ s x)) :=
    (density_measurable μ s).ennreal_ofReal
  have hf : ∀ᵐ x ∂(volume : Measure ℝ), ENNReal.ofReal (density μ s x) < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  simpa only [law, ENNReal.toReal_ofReal (density_nonneg μ s hs _), smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (g := g) hm hf)

theorem cdf_eq (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    cdf (law μ s) y = cdfFunction μ s y := by
  have h := setIntegral_density μ s hs (fun _ => 1) (measurableSet_Iic (a := y))
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  rw [cdf, h, integral_Iic_density μ s hs y]

/-- Primitive for the lower centered first moment. -/
def lowerMeanPrimitive (μ s x : ℝ) : ℝ :=
  (x - μ) * cdfFunction μ s x - s * softplus (standardized μ s x)

/-- Primitive for the upper centered first moment. -/
def upperMeanPrimitive (μ s x : ℝ) : ℝ :=
  (x - μ) * (cdfFunction μ s x - 1) - s * softplus (-standardized μ s x)

theorem lowerMeanPrimitive_hasDerivAt (μ s : ℝ) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (lowerMeanPrimitive μ s) ((x - μ) * density μ s x) x := by
  have hprod := ((hasDerivAt_id x).sub_const μ).mul (cdfFunction_hasDerivAt μ s hs x)
  have hp := (softplus_hasDerivAt (standardized μ s x)).comp x
    (standardized_hasDerivAt μ s hs x)
  convert (hprod.sub (hp.const_mul s)) using 1
  simp only [lowerMeanPrimitive, cdfFunction, density, id_eq]
  field_simp [hs.ne']
  ring

theorem upperMeanPrimitive_hasDerivAt (μ s : ℝ) (hs : 0 < s) (x : ℝ) :
    HasDerivAt (upperMeanPrimitive μ s) ((x - μ) * density μ s x) x := by
  have hprod := ((hasDerivAt_id x).sub_const μ).mul
    ((cdfFunction_hasDerivAt μ s hs x).sub_const 1)
  have hzn : HasDerivAt (fun x => -standardized μ s x) (-(1 / s)) x := by
    convert (standardized_hasDerivAt μ s hs x).neg using 1 <;> simp
  have hp := (softplus_hasDerivAt (-standardized μ s x)).comp x hzn
  convert (hprod.sub (hp.const_mul s)) using 1
  simp only [upperMeanPrimitive, cdfFunction, density, Real.sigmoid_neg, id_eq]
  field_simp [hs.ne']
  ring

private theorem sigmoid_le_exp (z : ℝ) : Real.sigmoid z ≤ Real.exp z := by
  have he : Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp [Real.exp_ne_zero z]
    ring
  rw [he]
  exact div_le_self (Real.exp_pos z).le (by linarith [Real.exp_pos z])

private theorem sigmoid_mul_tendsto_atBot :
    Tendsto (fun z : ℝ => z * Real.sigmoid z) atBot (𝓝 0) := by
  have he : Tendsto (fun z : ℝ => z * Real.exp z) atBot (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
    convert h.neg using 1
    · funext z
      simp only [Function.comp_apply, pow_one]
      ring
    · simp
  have hlim : Tendsto (fun z : ℝ => -z * Real.sigmoid z) atBot (𝓝 0) := by
    apply squeeze_zero' (f := fun z : ℝ => -z * Real.sigmoid z)
      (g := fun z : ℝ => -z * Real.exp z)
    · filter_upwards [Iic_mem_atBot 0] with z hz
      exact mul_nonneg (neg_nonneg.mpr hz) (Real.sigmoid_nonneg z)
    · filter_upwards [Iic_mem_atBot 0] with z hz
      exact mul_le_mul_of_nonneg_left (sigmoid_le_exp z) (neg_nonneg.mpr hz)
    simpa only [neg_mul, neg_zero] using he.neg
  have h := hlim.neg
  simpa only [neg_mul, neg_neg, neg_zero] using h

private theorem lowerMeanPrimitive_tendsto_atBot (μ s : ℝ) (hs : 0 < s) :
    Tendsto (lowerMeanPrimitive μ s) atBot (𝓝 0) := by
  have hz := standardized_tendsto_atBot μ s hs
  have hprod := (sigmoid_mul_tendsto_atBot.comp hz).const_mul s
  have hsp := (softplus_tendsto_atBot.comp hz).const_mul s
  have h := hprod.sub hsp
  convert h using 1
  · funext x
    simp only [lowerMeanPrimitive, cdfFunction, standardized, Function.comp_apply]
    field_simp [hs.ne']
  · simp

private theorem upperMeanPrimitive_tendsto_atTop (μ s : ℝ) (hs : 0 < s) :
    Tendsto (upperMeanPrimitive μ s) atTop (𝓝 0) := by
  have hz := standardized_tendsto_atTop μ s hs
  have hprod := (sigmoid_mul_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp hz)).const_mul s
  have hsp := (softplus_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp hz)).const_mul s
  have h := hprod.sub hsp
  convert h using 1
  · funext x
    simp only [upperMeanPrimitive, cdfFunction, standardized, Function.comp_apply, Real.sigmoid_neg]
    field_simp [hs.ne']
    ring
  · simp

private theorem centered_density_abs_integrable (μ s : ℝ) (hs : 0 < s) :
    Integrable (fun x => ‖(x - μ) * density μ s x‖) := by
  have hd (x : ℝ) : HasDerivAt (fun z => lowerMeanPrimitive μ s (-z))
      (-((-x - μ) * density μ s (-x))) x := by
    have h := (lowerMeanPrimitive_hasDerivAt μ s hs (-x)).comp x (hasDerivAt_neg' x)
    convert h using 1 <;> simp
  have hl : Tendsto (fun z => lowerMeanPrimitive μ s (-z)) atTop (𝓝 0) := by
    simpa using (lowerMeanPrimitive_tendsto_atBot μ s hs).comp tendsto_neg_atTop_atBot
  have hlo : IntegrableOn (fun z => -((-z - μ) * density μ s (-z))) (Ioi (-μ)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) _ hl
    intro x hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_lt (neg_lt.mp hx))) (density_nonneg μ s hs _))
  have hlo' : IntegrableOn (fun z => -((-z - μ) * density μ s (-z))) (Ici (-μ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hlo
  have hleft : IntegrableOn (fun x => ‖(x - μ) * density μ s x‖) (Iic μ) := by
    have h := hlo'.comp_neg_Iic
    apply h.congr_fun _ measurableSet_Iic
    intro x hx
    simp only [neg_neg, Real.norm_eq_abs]
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hx) (density_nonneg μ s hs x))]
  have hup : IntegrableOn (fun x => (x - μ) * density μ s x) (Ioi μ) := by
    apply integrableOn_Ioi_deriv_of_nonneg'
      (fun x _ => upperMeanPrimitive_hasDerivAt μ s hs x) _
      (upperMeanPrimitive_tendsto_atTop μ s hs)
    intro x hx
    exact mul_nonneg (sub_nonneg.mpr hx.le) (density_nonneg μ s hs x)
  have hright : IntegrableOn (fun x => ‖(x - μ) * density μ s x‖) (Ioi μ) := by
    apply hup.congr_fun _ measurableSet_Ioi
    intro x hx
    change (x - μ) * density μ s x = ‖(x - μ) * density μ s x‖
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (sub_nonneg.mpr hx.le) (density_nonneg μ s hs x))]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := μ)]
  exact integrableOn_union.mpr ⟨hleft, hright⟩

theorem centered_density_integrable (μ s : ℝ) (hs : 0 < s) :
    Integrable (fun x => (x - μ) * density μ s x) := by
  exact (integrable_norm_iff (((measurable_id.sub_const μ).mul
    (density_measurable μ s)).aestronglyMeasurable)).mp
      (centered_density_abs_integrable μ s hs)

theorem centered_integrable (μ s : ℝ) (hs : 0 < s) :
    Integrable (fun x : ℝ => x - μ) (law μ s) := by
  apply (integrable_iff_density μ s hs (fun x => x - μ)).mpr
  simpa only [mul_comm] using centered_density_integrable μ s hs

theorem integrable_id (μ s : ℝ) (hs : 0 < s) : Integrable id (law μ s) := by
  letI := law_probability μ s hs
  have h := (centered_integrable μ s hs).add (integrable_const μ)
  convert h using 1
  ext x
  simp only [id_eq, Pi.add_apply]
  ring

theorem lower_centered_density_integral (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Iic y, (x - μ) * density μ s x) =
      (y - μ) * cdfFunction μ s y - s * softplus (standardized μ s y) := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ => lowerMeanPrimitive_hasDerivAt μ s hs x)
    (centered_density_integrable μ s hs).integrableOn
    (lowerMeanPrimitive_tendsto_atBot μ s hs), sub_zero]
  rfl

theorem upper_centered_density_integral (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Ioi y, (x - μ) * density μ s x) =
      (y - μ) * (1 - cdfFunction μ s y) + s * softplus (-standardized μ s y) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => upperMeanPrimitive_hasDerivAt μ s hs x)
    (centered_density_integrable μ s hs).integrableOn
    (upperMeanPrimitive_tendsto_atTop μ s hs)]
  dsimp only [upperMeanPrimitive]
  ring

theorem lower_centered_moment (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Iic y, (x - μ) ∂law μ s) =
      (y - μ) * cdfFunction μ s y - s * softplus (standardized μ s y) := by
  rw [setIntegral_density μ s hs (fun x => x - μ) measurableSet_Iic,
    show (fun x => density μ s x * (x - μ)) = (fun x => (x - μ) * density μ s x) from
      funext fun x => mul_comm _ _, lower_centered_density_integral μ s hs y]

theorem upper_centered_moment (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Ioi y, (x - μ) ∂law μ s) =
      (y - μ) * (1 - cdfFunction μ s y) + s * softplus (-standardized μ s y) := by
  rw [setIntegral_density μ s hs (fun x => x - μ) measurableSet_Ioi,
    show (fun x => density μ s x * (x - μ)) = (fun x => (x - μ) * density μ s x) from
      funext fun x => mul_comm _ _, upper_centered_density_integral μ s hs y]

theorem centered_first_moment (μ s : ℝ) (hs : 0 < s) :
    (∫ x, (x - μ) ∂law μ s) = 0 := by
  have h := integral_add_compl (s := Iic (μ : ℝ)) measurableSet_Iic
    (centered_integrable μ s hs)
  rw [compl_Iic, lower_centered_moment μ s hs μ, upper_centered_moment μ s hs μ] at h
  have hz : standardized μ s μ = 0 := by simp [standardized]
  rw [hz] at h
  simp only [cdfFunction, Real.sigmoid_zero, sub_self, zero_mul, neg_zero, zero_sub,
    softplus, Real.exp_zero] at h
  linarith

theorem first_moment (μ s : ℝ) (hs : 0 < s) : (∫ x, x ∂law μ s) = μ := by
  letI := law_probability μ s hs
  calc
    (∫ x, x ∂law μ s) = ∫ x, (x - μ) + μ ∂law μ s := by
      congr 1
      funext x
      ring
    _ = μ := by
      rw [integral_add (centered_integrable μ s hs) (integrable_const μ),
        centered_first_moment μ s hs, integral_const, measureReal_univ_eq_one, one_smul]
      ring

theorem lower_first_moment (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Iic y, x ∂law μ s) =
      y * cdfFunction μ s y - s * softplus (standardized μ s y) := by
  letI := law_probability μ s hs
  calc
    (∫ x in Iic y, x ∂law μ s) = ∫ x in Iic y, (x - μ) + μ ∂law μ s := by
      congr 1
      funext x
      ring
    _ = _ := by
      rw [integral_add (centered_integrable μ s hs).integrableOn
        (integrable_const μ).integrableOn, lower_centered_moment μ s hs y,
        setIntegral_const, smul_eq_mul]
      change _ + cdf (law μ s) y * μ = _
      rw [cdf_eq μ s hs y]
      ring

theorem upper_first_moment (μ s : ℝ) (hs : 0 < s) (y : ℝ) :
    (∫ x in Ioi y, x ∂law μ s) =
      y * (1 - cdfFunction μ s y) + s * softplus (-standardized μ s y) := by
  letI := law_probability μ s hs
  calc
    (∫ x in Ioi y, x ∂law μ s) = ∫ x in Ioi y, (x - μ) + μ ∂law μ s := by
      congr 1
      funext x
      ring
    _ = _ := by
      rw [integral_add (centered_integrable μ s hs).integrableOn
        (integrable_const μ).integrableOn, upper_centered_moment μ s hs y,
        setIntegral_const, smul_eq_mul]
      change _ + (law μ s).real (Ioi y) * μ = _
      have htail : (law μ s).real (Ioi y) = 1 - cdfFunction μ s y := by
        rw [← cdf_eq μ s hs y, cdf, ← compl_Iic, measureReal_compl measurableSet_Iic,
          measureReal_univ_eq_one]
      rw [htail]
      ring

end

end GeoLean.Statistics.LogisticLaw
