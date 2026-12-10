import GeoLean.Statistics.GammaCRPS
import GeoLean.Statistics.ScalarCDFDensity
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# A closed form for the integral of a squared gamma CDF

The derivative of a combination of the gamma, shape-shifted gamma and
doubled-shape CDFs is the square of the original CDF. This evaluates
the part of the threshold integral removed by left censoring.
-/

namespace GeoLean.Statistics.GammaLowerSquareCDF

open MeasureTheory Set Filter
open GammaLaw (law density)
open ProbabilityTheory (gammaPDFReal beta)
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

private theorem cdf_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    cdf (law a r) x = ∫ t in Iic x, density a r t := by
  letI := GammaLaw.probability a r ha hr
  exact (ProbabilityTheory.cdf_eq_real (law a r) x).symm.trans
    (ProbabilityTheory.cdf_gammaMeasure_eq_integral ha hr x)

private theorem density_continuousAt (a r : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (density a r) x := by
  have hpow := Real.continuousAt_rpow_const x (a - 1) (Or.inl hx.ne')
  have hexp : ContinuousAt (fun t : ℝ => Real.exp (-(r * t))) x := by fun_prop
  refine ((continuousAt_const.mul hpow).mul hexp : ContinuousAt
    (fun t => r ^ a / Real.Gamma a * t ^ (a - 1) * Real.exp (-(r * t))) x).congr ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact (if_pos ht.le).symm

theorem cdf_continuous (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Continuous (cdf (law a r)) :=
  ScalarCDFDensity.continuous_cdf (law a r) (GammaLaw.density_integrable a r ha hr)
    (cdf_density a r ha hr)

theorem cdf_hasDerivAt (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (law a r)) (density a r x) x :=
  ScalarCDFDensity.hasDerivAt_cdf (law a r) (GammaLaw.density_integrable a r ha hr)
    (cdf_density a r ha hr) (density_continuousAt a r hx)

private theorem density_overlap_of_pos (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) :
    density a r x * (density a r x * x) =
      GammaCRPS.overlap a * density (2 * a) (2 * r) x := by
  have hcont (p b : ℝ) : ContinuousOn (density p b) (Ioi 0) :=
    fun _ h => (density_continuousAt p b (mem_Ioi.mp h)).continuousWithinAt
  have hl : ContinuousOn (fun t => density a r t * (density a r t * t)) (Ioi 0) :=
    (hcont a r).mul ((hcont a r).mul continuous_id.continuousOn)
  have hr' : ContinuousOn (fun t => GammaCRPS.overlap a * density (2 * a) (2 * r) t) (Ioi 0) :=
    continuousOn_const.mul (hcont (2 * a) (2 * r))
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae (GammaCRPS.density_overlap_ae a r ha hr))
    isOpen_Ioi hl hr' hx

private def primitive (a r x : ℝ) : ℝ :=
  (x + a / r) * cdf (law a r) x ^ 2 -
    2 * (a / r) * cdf (law a r) x * cdf (law (a + 1) r) x -
    (2 * GammaCRPS.overlap a / r) * cdf (law (2 * a) (2 * r)) x

private theorem primitive_hasDerivAt (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive a r) (cdf (law a r) x ^ 2) x := by
  have hd := cdf_hasDerivAt a r ha hr hx
  have hd₁ := cdf_hasDerivAt (a + 1) r (by linarith) hr hx
  have hd₂ := cdf_hasDerivAt (2 * a) (2 * r) (mul_pos two_pos ha) (mul_pos two_pos hr) hx
  have ht := ((((hasDerivAt_id x).add_const (a / r)).mul (hd.pow 2)).sub
    ((hd.const_mul (2 * (a / r))).mul hd₁)).sub (hd₂.const_mul (2 * GammaCRPS.overlap a / r))
  convert ht using 1
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, one_mul]
  symm
  have hshift := GammaCRPS.cdf_shift a r ha hr x
  have hmoment := (GammaLaw.density_first_moment a r ha hr x).symm
  have hover := (density_overlap_of_pos a r ha hr hx).symm
  calc
    _ = cdf (law a r) x ^ 2 + 2 * density a r x *
          ((x + a / r) * cdf (law a r) x - (a / r) * cdf (law (a + 1) r) x) -
        2 * cdf (law a r) x * ((a / r) * density (a + 1) r x) -
        (2 / r) * (GammaCRPS.overlap a * density (2 * a) (2 * r) x) := by ring
    _ = _ := by rw [hshift, hmoment, hover]; ring

private theorem primitive_continuous (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Continuous (primitive a r) := by
  have h := cdf_continuous a r ha hr
  have h₁ := cdf_continuous (a + 1) r (by linarith) hr
  have h₂ := cdf_continuous (2 * a) (2 * r) (mul_pos two_pos ha) (mul_pos two_pos hr)
  unfold primitive
  fun_prop

theorem lower_square_cdf (a r c : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ t in Iio c, cdf (law a r) t ^ 2) =
      (c + a / r) * cdf (law a r) c ^ 2 -
      2 * (a / r) * cdf (law a r) c * cdf (law (a + 1) r) c -
      (1 / (r * beta (1 / 2) a)) * cdf (law (2 * a) (2 * r)) c := by
  have hc : 1 / (r * beta (1 / 2) a) = 2 * GammaCRPS.overlap a / r := by
    rw [GammaCRPS.twice_overlap_eq_inv_beta a ha]
    ring
  rw [hc]
  change (∫ t in Iio c, cdf (law a r) t ^ 2) = primitive a r c
  have hzero {t : ℝ} (ht : t ≤ 0) : primitive a r t = 0 := by
    simp only [primitive, GammaLaw.cdf_of_nonpos a r ha hr ht,
      GammaLaw.cdf_of_nonpos (a + 1) r (by linarith) hr ht,
      GammaLaw.cdf_of_nonpos (2 * a) (2 * r) (mul_pos two_pos ha) (mul_pos two_pos hr) ht,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
  rcases le_total c 0 with hc | hc
  · rw [hzero hc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      rw [GammaLaw.cdf_of_nonpos a r ha hr ((mem_Iio.mp ht).le.trans hc)]
      norm_num
  · let f := fun t => cdf (law a r) t ^ 2
    have hcdf := (cdf_continuous a r ha hr).pow 2
    have hi : IntervalIntegrable f volume 0 c := hcdf.intervalIntegrable _ _
    have hbelow : EqOn f (fun _ => 0) (Iio 0) := fun t ht => by
      simp [f, GammaLaw.cdf_of_nonpos a r ha hr (mem_Iio.mp ht).le]
    have hz : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Iio (0 : ℝ)) :=
      integrable_zero _ _ _
    have hfi : IntegrableOn f (Iio 0) := hz.congr_fun hbelow.symm measurableSet_Iio
    have hfinite : IntegrableOn f (Ico 0 c) :=
      (integrableOn_congr_set_ae Ico_ae_eq_Ioc).mpr hi.1
    have hleft : (∫ t in Iio (0 : ℝ), f t) = 0 := setIntegral_eq_zero_of_forall_eq_zero hbelow
    have hd : Disjoint (Iio (0 : ℝ)) (Ico 0 c) :=
      disjoint_left.mpr fun _ ht hs => (not_lt_of_ge hs.1) ht
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc
      (primitive_continuous a r ha hr).continuousOn
      (fun _ ht => primitive_hasDerivAt a r ha hr ht.1) hi
    rw [hzero le_rfl, sub_zero, intervalIntegral.integral_of_le hc] at he
    change (∫ t in Iio c, f t) = _
    rw [← Iio_union_Ico_eq_Iio hc, setIntegral_union hd measurableSet_Ico hfi hfinite,
      hleft, zero_add, setIntegral_congr_set Ico_ae_eq_Ioc, he]

end

end GeoLean.Statistics.GammaLowerSquareCDF
