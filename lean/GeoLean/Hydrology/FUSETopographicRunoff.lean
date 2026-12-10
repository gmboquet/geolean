import GeoLean.Statistics.GammaExponentialMoment
import GeoLean.Numerics.ExponentialMidpointBins
import Mathlib.Probability.Moments.Variance

/-!
# FUSE TOPMODEL terrain moments and saturation excess

Clark et al. (2008), §4.6–4.7, Eqs. (6d) and (7)–(11). A gamma
variate describes the log-topographic index after subtracting the offset 3.
The infinite terrain moment and the finite public NCAR midpoint algorithm
are separate closures. The mean, shape and baseflow exponent are supplied
as source parameters.
-/

namespace GeoLean.Hydrology.FUSETopographicRunoff

open MeasureTheory ProbabilityTheory Set
open GeoLean.Statistics.GammaLaw (law)
open GeoLean.Statistics.GammaExponentialMoment (factor)
open scoped ProbabilityTheory

noncomputable section

def scale (mean shape : ℝ) : ℝ := (mean - 3) / shape

def rate (mean shape : ℝ) : ℝ := 1 / scale mean shape

def terrainLaw (mean shape : ℝ) : Measure ℝ := (law shape (rate mean shape)).map (fun x => x + 3)

theorem scale_pos (mean shape : ℝ) (hm : 3 < mean) (ha : 0 < shape) :
    0 < scale mean shape := div_pos (sub_pos.mpr hm) ha

theorem rate_pos (mean shape : ℝ) (hm : 3 < mean) (ha : 0 < shape) :
    0 < rate mean shape := one_div_pos.mpr (scale_pos mean shape hm ha)

private theorem shift_measurable : Measurable (fun x : ℝ => x + 3) := by fun_prop

theorem terrainLaw_probability (mean shape : ℝ) (hm : 3 < mean) (ha : 0 < shape) :
    IsProbabilityMeasure (terrainLaw mean shape) := by
  letI := GeoLean.Statistics.GammaLaw.probability shape (rate mean shape) ha (rate_pos mean shape hm ha)
  exact Measure.isProbabilityMeasure_map shift_measurable.aemeasurable

theorem terrainCDF (mean shape z : ℝ) (hm : 3 < mean) (ha : 0 < shape) :
    cdf (terrainLaw mean shape) z = cdf (law shape (rate mean shape)) (z - 3) := by
  letI := GeoLean.Statistics.GammaLaw.probability shape (rate mean shape) ha (rate_pos mean shape hm ha)
  letI := terrainLaw_probability mean shape hm ha
  rw [cdf_eq_real, cdf_eq_real, terrainLaw, measureReal_def, measureReal_def,
    Measure.map_apply shift_measurable measurableSet_Iic]
  congr 2
  ext x
  simp only [mem_preimage, mem_Iic]
  constructor <;> intro h <;> linarith

theorem terrainCDF_of_le_offset (mean shape z : ℝ) (hm : 3 < mean) (ha : 0 < shape) (hz : z ≤ 3) :
    cdf (terrainLaw mean shape) z = 0 := by
  letI := GeoLean.Statistics.GammaLaw.probability shape (rate mean shape) ha (rate_pos mean shape hm ha)
  rw [terrainCDF mean shape z hm ha, cdf_eq_real]
  exact GeoLean.Statistics.GammaLaw.cdf_of_nonpos shape (rate mean shape) ha
    (rate_pos mean shape hm ha) (sub_nonpos.mpr hz)

theorem printed_density (mean shape z : ℝ) (hm : 3 < mean) (ha : 0 < shape) (hz : 3 ≤ z) :
    GeoLean.Statistics.GammaLaw.density shape (rate mean shape) (z - 3) =
      1 / (scale mean shape * Real.Gamma shape) *
        ((z - 3) / scale mean shape) ^ (shape - 1) * Real.exp (-((z - 3) / scale mean shape)) := by
  let c := scale mean shape
  have hc := scale_pos mean shape hm ha
  unfold GeoLean.Statistics.GammaLaw.density gammaPDFReal
  rw [if_pos (sub_nonneg.mpr hz)]
  change (1 / c) ^ shape / Real.Gamma shape * (z - 3) ^ (shape - 1) *
    Real.exp (-((1 / c) * (z - 3))) = _
  rw [Real.div_rpow zero_le_one hc.le, Real.one_rpow,
    Real.div_rpow (sub_nonneg.mpr hz) hc.le, Real.rpow_sub_one hc.ne',
    show (1 / c) * (z - 3) = (z - 3) / c by ring]
  change _ = 1 / (c * Real.Gamma shape) * ((z - 3) ^ (shape - 1) / (c ^ shape / c)) *
    Real.exp (-((z - 3) / c))
  field_simp [hc.ne', (Real.rpow_pos_of_pos hc shape).ne', (Real.Gamma_pos_of_pos ha).ne']
  change _ = c ^ shape * (z - 3) ^ (shape - 1) * c / (c * c ^ shape)
  apply (eq_div_iff (mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hc shape).ne')).2
  ring

theorem terrain_mean (mean shape : ℝ) (hm : 3 < mean) (ha : 0 < shape) :
    (∫ x, x ∂terrainLaw mean shape) = mean := by
  have hr := rate_pos mean shape hm ha
  letI := GeoLean.Statistics.GammaLaw.probability shape (rate mean shape) ha hr
  rw [terrainLaw, integral_map shift_measurable.aemeasurable (by fun_prop)]
  have hi : Integrable (fun x : ℝ => x) (law shape (rate mean shape)) :=
    GeoLean.Statistics.GammaLaw.integrable_id shape (rate mean shape) ha hr
  rw [integral_add hi
      (integrable_const (3 : ℝ)), GeoLean.Statistics.GammaLaw.first_moment shape (rate mean shape) ha hr,
    integral_const, measureReal_univ_eq_one, one_smul]
  unfold rate scale
  field_simp
  ring

theorem terrain_variance (mean shape : ℝ) (hm : 3 < mean) (ha : 0 < shape) :
    Var[(fun x : ℝ => x); terrainLaw mean shape] = (scale mean shape) ^ 2 * shape := by
  have hr := rate_pos mean shape hm ha
  letI := GeoLean.Statistics.GammaLaw.probability shape (rate mean shape) ha hr
  rw [terrainLaw, variance_map (by fun_prop) shift_measurable.aemeasurable]
  change Var[fun x : ℝ => id x + 3; law shape (rate mean shape)] = _
  rw [variance_add_const (by fun_prop)]
  change Var[(fun x : ℝ => x); law shape (rate mean shape)] = _
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq (by fun_prop)).2
    (GeoLean.Statistics.GammaLaw.integrable_sq shape (rate mean shape) ha hr))]
  change (∫ x, x ^ 2 ∂law shape (rate mean shape)) -
    (∫ x, x ∂law shape (rate mean shape)) ^ 2 = _
  rw [GeoLean.Statistics.GammaLaw.second_moment shape (rate mean shape) ha hr,
    GeoLean.Statistics.GammaLaw.first_moment shape (rate mean shape) ha hr]
  unfold rate
  field_simp
  ring

private theorem power_in_shifted_coordinates (exponent x : ℝ) :
    Real.exp ((x + 3) / exponent) = Real.exp (3 / exponent) * Real.exp ((1 / exponent) * x) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Eq. (8) is an infinite moment above the support offset. This
integrability criterion is stronger than positivity of the parameters. -/
theorem power_moment_finite_iff (mean shape exponent : ℝ) (hm : 3 < mean)
    (ha : 0 < shape) (hn : 0 < exponent) :
    Integrable (fun z => Real.exp (z / exponent)) (terrainLaw mean shape) ↔ scale mean shape < exponent := by
  have hr := rate_pos mean shape hm ha
  rw [terrainLaw, integrable_map_measure (by fun_prop) shift_measurable.aemeasurable]
  change Integrable (fun x => Real.exp ((x + 3) / exponent)) (law shape (rate mean shape)) ↔ _
  simp_rw [power_in_shifted_coordinates]
  rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_pos _).ne'),
    GeoLean.Statistics.GammaExponentialMoment.integrable_exp_iff shape (rate mean shape) _ ha hr,
    rate, one_div_lt_one_div hn (scale_pos mean shape hm ha)]

def powerMean (mean shape exponent : ℝ) : ℝ :=
  ∫ z, Real.exp (z / exponent) ∂terrainLaw mean shape

theorem powerMean_eq (mean shape exponent : ℝ) (hm : 3 < mean) (ha : 0 < shape)
    (hn : scale mean shape < exponent) :
    powerMean mean shape exponent =
      Real.exp (3 / exponent) * factor shape (rate mean shape) (1 / exponent) := by
  have hs := scale_pos mean shape hm ha
  have hr := rate_pos mean shape hm ha
  have hq : 1 / exponent < rate mean shape := one_div_lt_one_div_of_lt hs hn
  rw [powerMean, terrainLaw, integral_map shift_measurable.aemeasurable (by fun_prop)]
  simp_rw [power_in_shifted_coordinates]
  rw [integral_const_mul, GeoLean.Statistics.GammaExponentialMoment.integral_exp _ _ _ ha hr hq]

theorem power_tail_eq (mean shape exponent cutoff : ℝ) (hm : 3 < mean) (ha : 0 < shape)
    (hn : scale mean shape < exponent) :
    (∫ x in Ioi (cutoff - 3), Real.exp ((x + 3) / exponent) ∂law shape (rate mean shape)) =
      Real.exp (3 / exponent) * (factor shape (rate mean shape) (1 / exponent) *
        (1 - cdf (law shape (rate mean shape - 1 / exponent)) (cutoff - 3))) := by
  have hs := scale_pos mean shape hm ha
  have hr := rate_pos mean shape hm ha
  have hq : 1 / exponent < rate mean shape := one_div_lt_one_div_of_lt hs hn
  simp_rw [power_in_shifted_coordinates]
  rw [integral_const_mul, GeoLean.Statistics.GammaExponentialMoment.upper_integral_exp _ _ _ _ ha hr hq]

/-- The topographic-moment interval in the public NCAR `mean_tipow` routine. -/
def archivedMidpointMean (mean shape exponent : ℝ) : ℝ :=
  GeoLean.Numerics.ExponentialMidpointBins.midpointSum (terrainLaw mean shape) (1 / exponent) 0 (1 / 40) 2000

theorem archived_midpoint_enclosure (mean shape exponent : ℝ) (hm : 3 < mean)
    (ha : 0 < shape) (hn : 0 < exponent) :
    let truncated := ∫ z in Ioc 0 50, Real.exp (z / exponent) ∂terrainLaw mean shape
    Real.exp (-(1 / (80 * exponent))) * archivedMidpointMean mean shape exponent ≤ truncated ∧
    truncated ≤ Real.exp (1 / (80 * exponent)) * archivedMidpointMean mean shape exponent := by
  letI := terrainLaw_probability mean shape hm ha
  have h := GeoLean.Numerics.ExponentialMidpointBins.uniform_mesh_enclosure
    (terrainLaw mean shape) (1 / exponent) 0 (1 / 40) 2000 (one_div_pos.mpr hn).le (by norm_num)
  have hk : (1 / exponent) * (1 / 40) / 2 = 1 / (80 * exponent) := by ring
  have hz (z : ℝ) : (1 / exponent) * z = z / exponent := by ring
  have hcut : (0 : ℝ) + ((2000 : ℕ) : ℝ) * (1 / 40) = 50 := by norm_num
  simp only [hk] at h
  simpa only [archivedMidpointMean, hz, hcut] using h

/-- Add the omitted moment to the mesh enclosure when the unbounded
moment exists. The omitted mass is measured under the tilted gamma law. -/
theorem archived_midpoint_full_enclosure (mean shape exponent : ℝ) (hm : 3 < mean)
    (ha : 0 < shape) (hn : scale mean shape < exponent) :
    let tail := Real.exp (3 / exponent) * (factor shape (rate mean shape) (1 / exponent) *
      (1 - cdf (law shape (rate mean shape - 1 / exponent)) 47))
    Real.exp (-(1 / (80 * exponent))) * archivedMidpointMean mean shape exponent + tail ≤
      powerMean mean shape exponent ∧
    powerMean mean shape exponent ≤
      Real.exp (1 / (80 * exponent)) * archivedMidpointMean mean shape exponent + tail := by
  have hn₀ := (scale_pos mean shape hm ha).trans hn
  letI := terrainLaw_probability mean shape hm ha
  let f := fun z => Real.exp (z / exponent)
  have hi : Integrable f (terrainLaw mean shape) := (power_moment_finite_iff _ _ _ hm ha hn₀).2 hn
  have hz : terrainLaw mean shape (Iic 0) = 0 := by
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    rw [← cdf_eq_real, terrainCDF_of_le_offset mean shape 0 hm ha (by norm_num)]
  have hsplit := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi
  rw [setIntegral_measure_zero _ hz, zero_add, compl_Iic,
    ← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 50),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi.integrableOn hi.integrableOn] at hsplit
  have htail : (∫ z in Ioi 50, f z ∂terrainLaw mean shape) =
      Real.exp (3 / exponent) * (factor shape (rate mean shape) (1 / exponent) *
        (1 - cdf (law shape (rate mean shape - 1 / exponent)) 47)) := by
    unfold terrainLaw
    rw [setIntegral_map measurableSet_Ioi (by fun_prop) shift_measurable.aemeasurable]
    have hpre : (fun x : ℝ => x + 3) ⁻¹' Ioi 50 = Ioi ((50 : ℝ) - 3) := by
      ext x
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [hpre]
    simpa only [show (50 : ℝ) - 3 = 47 by norm_num] using power_tail_eq mean shape exponent 50 hm ha hn
  have hmesh := archived_midpoint_enclosure mean shape exponent hm ha hn₀
  change _ ≤ (∫ z, f z ∂terrainLaw mean shape) ∧ (∫ z, f z ∂terrainLaw mean shape) ≤ _
  rw [← hsplit, htail]
  exact ⟨add_le_add_right hmesh.1 _, add_le_add_right hmesh.2 _⟩

/-- The published parameter boxes include a strictly interior point where
the unbounded power-transformed mean in Eq. (8) diverges. -/
theorem parameter_box_allows_divergence :
    ∃ mean shape exponent : ℝ, mean ∈ Ioo 5 10 ∧ shape ∈ Ioo 2 5 ∧ exponent ∈ Ioo 1 10 ∧
      scale mean shape ∈ Ioo 2 5 ∧
      ¬ Integrable (fun z => Real.exp (z / exponent)) (terrainLaw mean shape) := by
  refine ⟨9, 5 / 2, 2, by norm_num, by norm_num, by norm_num, by norm_num [scale], ?_⟩
  rw [power_moment_finite_iff _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num [scale]

/-- Eqs. (10a)–(10b) use a positive lower-zone storage and positive
normalizing terrain moment. -/
def criticalIndex (powerMean exponent storage capacity : ℝ) : ℝ :=
  Real.log ((powerMean / (storage / capacity)) ^ exponent)

def saturatedArea (mean shape powerMean exponent storage capacity : ℝ) : ℝ :=
  1 - cdf (terrainLaw mean shape) (criticalIndex powerMean exponent storage capacity)

/-- Eq. (6d) uses the moment as its baseflow normalizer and `depth * exponent`
as the reference storage. -/
def powerBaseflow (coefficient depth powerMean exponent storage : ℝ) : ℝ :=
  (coefficient * depth / powerMean ^ exponent) * (storage / (depth * exponent)) ^ exponent

theorem powerBaseflow_bounds (coefficient depth powerMean exponent storage : ℝ)
    (hk : 0 ≤ coefficient) (hd : 0 < depth) (hp : 0 < powerMean) (hn : 0 < exponent)
    (hs : 0 ≤ storage) (hcap : storage ≤ depth * exponent) :
    0 ≤ powerBaseflow coefficient depth powerMean exponent storage ∧
      powerBaseflow coefficient depth powerMean exponent storage ≤ coefficient * depth / powerMean ^ exponent := by
  have h := mul_pos hd hn
  have hratio := div_nonneg hs h.le
  have hweight := Real.rpow_le_one hratio ((div_le_one h).2 hcap) hn.le
  have hscale := div_nonneg (mul_nonneg hk hd.le) (Real.rpow_pos_of_pos hp exponent).le
  exact ⟨mul_nonneg hscale (Real.rpow_nonneg hratio _), mul_le_of_le_one_right hscale hweight⟩

theorem saturatedArea_eq_upper_mass (mean shape powerMean exponent storage capacity : ℝ)
    (hm : 3 < mean) (ha : 0 < shape) :
    saturatedArea mean shape powerMean exponent storage capacity =
      (terrainLaw mean shape).real (Ioi (criticalIndex powerMean exponent storage capacity)) := by
  letI := terrainLaw_probability mean shape hm ha
  rw [saturatedArea, ← compl_Iic, measureReal_compl measurableSet_Iic,
    measureReal_univ_eq_one, cdf_eq_real]

theorem saturatedArea_mono (mean shape powerMean exponent capacity : ℝ)
    (hp : 0 < powerMean) (hn : 0 ≤ exponent) (hc : 0 < capacity) :
    MonotoneOn (fun storage => saturatedArea mean shape powerMean exponent storage capacity) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x / capacity := div_pos hx hc
  have hy' : 0 < y / capacity := div_pos hy hc
  have hd := div_le_div_of_nonneg_left hp.le hx' (div_le_div_of_nonneg_right hxy hc.le)
  have hlog : criticalIndex powerMean exponent y capacity ≤ criticalIndex powerMean exponent x capacity := by
    unfold criticalIndex
    rw [Real.log_rpow (div_pos hp hy'), Real.log_rpow (div_pos hp hx')]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hp hy') hd) hn
  exact sub_le_sub_left (monotone_cdf _ hlog) 1

theorem saturation_runoff_bounds (mean shape powerMean exponent storage capacity rain : ℝ)
    (hr : 0 ≤ rain) :
    0 ≤ saturatedArea mean shape powerMean exponent storage capacity * rain ∧
      saturatedArea mean shape powerMean exponent storage capacity * rain ≤ rain := by
  have h₀ := cdf_nonneg (terrainLaw mean shape) (criticalIndex powerMean exponent storage capacity)
  have h₁ := cdf_le_one (terrainLaw mean shape) (criticalIndex powerMean exponent storage capacity)
  exact ⟨mul_nonneg (sub_nonneg.mpr h₁) hr, mul_le_of_le_one_left hr (by unfold saturatedArea; linarith)⟩

/-- Compose the printed TOPMODEL surface runoff and baseflow branches
with the finite Eq. (8) moment and a positive bounded storage. -/
theorem printed_topmodel_fluxes (mean shape exponent coefficient depth storage rain : ℝ)
    (hm : 3 < mean) (ha : 0 < shape) (hn : scale mean shape < exponent)
    (hk : 0 ≤ coefficient) (hd : 0 < depth) (hs : 0 < storage)
    (hcap : storage ≤ depth * exponent) (hrain : 0 ≤ rain) :
    let normalizer := powerMean mean shape exponent
    let surfaceRunoff := saturatedArea mean shape normalizer exponent storage (depth * exponent) * rain
    let baseflow := powerBaseflow coefficient depth normalizer exponent storage
    0 < normalizer ∧ surfaceRunoff ∈ Icc 0 rain ∧
      baseflow ∈ Icc 0 (coefficient * depth / normalizer ^ exponent) := by
  have hn₀ := (scale_pos mean shape hm ha).trans hn
  have hq : 1 / exponent < rate mean shape := one_div_lt_one_div_of_lt (scale_pos mean shape hm ha) hn
  have hnorm : 0 < powerMean mean shape exponent := by
    rw [powerMean_eq _ _ _ hm ha hn, factor]
    exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
      (div_pos (rate_pos mean shape hm ha) (sub_pos.mpr hq)) _)
  exact ⟨hnorm, saturation_runoff_bounds _ _ _ _ _ _ _ hrain,
    powerBaseflow_bounds _ _ _ _ _ hk hd hnorm hn₀ hs.le hcap⟩

end

end GeoLean.Hydrology.FUSETopographicRunoff
