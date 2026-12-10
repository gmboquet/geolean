import GeoLean.Statistics.BetaLaw
import GeoLean.Statistics.ScalarCDFWeightedIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Beta probability-weighted moments and CRPS

The derivative of the beta boundary term equals the density times an
affine function. Applying this identity to an upper truncated moment
gives a probability-weighted moment whose correction is a beta integral
with doubled shape parameters.
-/

namespace GeoLean.Statistics.BetaCRPS

open MeasureTheory Set
open ProbabilityTheory (beta beta_pos betaPDFReal)
open ContinuousRankedProbabilityScore (cdf score)
open BetaLaw (law density)

noncomputable section

private def rawBoundary (a b x : ℝ) : ℝ := x ^ a * (1 - x) ^ b / beta a b

/-- Boundary term in the upper first moment. It vanishes outside the support. -/
def boundary (a b x : ℝ) : ℝ := if x ∈ Ioo (0 : ℝ) 1 then rawBoundary a b x else 0

private def kernelDerivative (a b x : ℝ) : ℝ := density a b x * (a - (a + b) * x)

private theorem boundary_eq_raw (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : boundary a b x = rawBoundary a b x := by
  rcases eq_or_lt_of_le hx.1 with he | hlo
  · subst x
    simp [boundary, rawBoundary, Real.zero_rpow ha.ne']
  rcases eq_or_lt_of_le hx.2 with he | hhi
  · subst x
    simp [boundary, rawBoundary, Real.zero_rpow hb.ne']
  exact if_pos ⟨hlo, hhi⟩

private theorem rawBoundary_hasDerivAt (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (rawBoundary a b) (kernelDerivative a b x) x := by
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  have hs : 0 < x ∧ x < 1 := hx
  have h₁ := Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.1.ne')
  have h₂ := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := b)
    (Or.inl hx'.ne')
  have h₃ : HasDerivAt (fun t : ℝ => (1 - t) ^ b) (-(b * (1 - x) ^ (b - 1))) x := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, neg_mul, one_mul] using h₂
  convert (h₁.mul h₃).div_const (beta a b) using 1
  simp only [kernelDerivative, density, betaPDFReal, if_pos hs, Real.rpow_sub_one hx.1.ne',
    Real.rpow_sub_one hx'.ne']
  field_simp [hx.1.ne', hx'.ne']
  ring

private theorem kernelDerivative_integrable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (kernelDerivative a b) := by
  have hpa : 0 < a + 1 := by linarith
  have hi := (BetaLaw.density_integrable (a + 1) b hpa hb).const_mul (a / (a + b))
  have hi' : Integrable (fun x => density a b x * x) := by
    simpa only [BetaLaw.density_first_moment a b ha hb] using hi
  convert ((BetaLaw.density_integrable a b ha hb).const_mul a).sub (hi'.const_mul (a + b)) using 1
  ext x
  simp only [kernelDerivative, Pi.sub_apply]
  ring

private theorem kernelDerivative_zero (a b : ℝ) {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    kernelDerivative a b x = 0 := by
  simp [kernelDerivative, betaPDFReal, show ¬ (0 < x ∧ x < 1) from hx]

private theorem derivative_upper_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    (∫ x in Ioi y, kernelDerivative a b x) = -boundary a b y := by
  by_cases hy : y ≤ 1
  · let l := max 0 y
    have hl : l ≤ 1 := max_le (by norm_num) hy
    have hder : ∀ x ∈ Ioo l 1, HasDerivAt (rawBoundary a b) (kernelDerivative a b x) x :=
      fun x hx => rawBoundary_hasDerivAt a b ⟨(le_max_left 0 y).trans_lt hx.1, hx.2⟩
    have hcont : ContinuousOn (rawBoundary a b) (Icc l 1) := by
      unfold rawBoundary
      exact (((continuous_id.rpow_const (fun _ => Or.inr ha.le)).mul
        ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hb.le))).div_const _).continuousOn
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl hcont hder
      (kernelDerivative_integrable a b ha hb).intervalIntegrable
    rw [intervalIntegral.integral_of_le hl] at h
    have hcut : (Ioc l 1).indicator (kernelDerivative a b) =
        (Ioi y).indicator (kernelDerivative a b) := by
      funext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have he : x ∈ Ioc l 1 ↔ x ∈ Ioi y := by
          change l < x ∧ x ≤ 1 ↔ y < x
          simp [l, hx.1, hx.2.le]
        simp only [indicator, he]
      · simp [indicator, kernelDerivative_zero a b hx]
    rw [← integral_indicator measurableSet_Ioi, ← hcut, integral_indicator measurableSet_Ioc, h]
    have hbnd := boundary_eq_raw a b ha hb (x := l) ⟨le_max_left _ _, hl⟩
    have he : boundary a b l = boundary a b y := by
      by_cases h0 : 0 ≤ y
      · rw [show l = y from max_eq_right h0]
      · simp [l, max_eq_left (le_of_not_ge h0), boundary, not_lt.mpr (le_of_not_ge h0)]
    rw [← hbnd, he]
    simp [rawBoundary, Real.zero_rpow hb.ne']
  · have hz : ∀ x ∈ Ioi y, kernelDerivative a b x = 0 :=
      fun _ hx => kernelDerivative_zero a b (fun h => hy (hx.le.trans h.2.le))
    rw [setIntegral_eq_zero_of_forall_eq_zero hz]
    simp [boundary, show ¬ y < 1 from fun h => hy h.le]

theorem upper_first_moment (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    (∫ x in Ioi y, x ∂law a b) = a / (a + b) * (1 - cdf (law a b) y) +
      boundary a b y / (a + b) := by
  letI := BetaLaw.probability a b ha hb
  have hlead : (∫ x in Ioi y, (a - (a + b) * x) ∂law a b) =
      -boundary a b y := by
    rw [BetaLaw.setIntegral_density a b ha hb _ measurableSet_Ioi]
    exact derivative_upper_integral a b ha hb y
  have hi : Integrable (fun x : ℝ => x) (law a b) := BetaLaw.integrable_id a b ha hb
  have htail : (law a b).real (Ioi y) = 1 - cdf (law a b) y := by
    rw [cdf, ← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one]
  rw [integral_sub (integrable_const a).integrableOn (hi.const_mul _).integrableOn,
    integral_const_mul, setIntegral_const, smul_eq_mul, htail] at hlead
  have hs : a + b ≠ 0 := (add_pos ha hb).ne'
  field_simp
  linarith only [hlead]

/-- Ratio of beta normalizers after combining the boundary term with the density. -/
def betaRatio (a b : ℝ) : ℝ := beta (2 * a) (2 * b) / beta a b ^ 2

private theorem density_boundary (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    density a b x * boundary a b x = betaRatio a b * density (2 * a) (2 * b) x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hs : 0 < x ∧ x < 1 := hx
    simp only [density, betaPDFReal, boundary, rawBoundary, if_pos hx, if_pos hs]
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    have hp : 0 < beta (2 * a) (2 * b) :=
      beta_pos (mul_pos two_pos ha) (mul_pos two_pos hb)
    have he₁ : x ^ (2 * a - 1) = x ^ (a - 1) * x ^ a := by
      rw [← Real.rpow_add hx.1, show a - 1 + a = 2 * a - 1 by ring]
    have he₂ : (1 - x) ^ (2 * b - 1) = (1 - x) ^ (b - 1) * (1 - x) ^ b := by
      rw [← Real.rpow_add hx',
        show b - 1 + b = 2 * b - 1 by ring]
    rw [he₁, he₂, betaRatio]
    have hp' : beta (a * 2) (b * 2) ≠ 0 := by
      simpa only [mul_comm a 2, mul_comm b 2] using hp.ne'
    field_simp [(beta_pos ha hb).ne', hp.ne', hp']
  · simp [boundary, betaPDFReal, show ¬ (0 < x ∧ x < 1) from hx]

theorem integral_boundary (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x, boundary a b x ∂law a b) = betaRatio a b := by
  have h2a : 0 < 2 * a := mul_pos two_pos ha
  have h2b : 0 < 2 * b := mul_pos two_pos hb
  letI := BetaLaw.probability (2 * a) (2 * b) h2a h2b
  have hn := BetaLaw.integral_density (2 * a) (2 * b) h2a h2b (fun _ => 1)
  simp only [mul_one] at hn
  rw [BetaLaw.integral_density a b ha hb, show
    (fun x => density a b x * boundary a b x) =
      (fun x => betaRatio a b * density (2 * a) (2 * b) x) from funext (density_boundary a b ha hb),
    integral_const_mul, ← hn, integral_const, measureReal_univ_eq_one, one_smul, mul_one]

theorem boundary_integrable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (boundary a b) (law a b) := by
  letI := BetaLaw.probability a b ha hb
  have hm : Measurable (boundary a b) := Measurable.ite measurableSet_Ioo
    (show Measurable (rawBoundary a b) from by unfold rawBoundary; fun_prop) measurable_const
  apply (integrable_const (1 / beta a b)).mono' hm.aestronglyMeasurable
  filter_upwards [BetaLaw.ae_support a b] with x hx
  have hx' := sub_pos.mpr hx.2
  have h₁ := Real.rpow_le_one hx.1.le hx.2.le ha.le
  have h₂ := Real.rpow_le_one hx'.le (by linarith only [hx.1]) hb.le
  have hp := beta_pos ha hb
  rw [boundary, if_pos hx, rawBoundary, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg
      (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx'.le _)) hp.le)]
  exact div_le_div_of_nonneg_right (mul_le_one₀ h₁ (Real.rpow_nonneg hx'.le _) h₂) hp.le

theorem cdf_weighted_first_moment (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x, x * cdf (law a b) x ∂law a b) =
      a / (a + b) / 2 + betaRatio a b / (a + b) := by
  letI := BetaLaw.probability a b ha hb
  have hi : Integrable (fun x : ℝ => x) (law a b) := BetaLaw.integrable_id a b ha hb
  have hc : Integrable (cdf (law a b)) (law a b) := by
    simpa only [one_mul] using ScalarCDFWeightedIntegral.integrable_mul_cdf (law a b)
      (integrable_const (1 : ℝ))
  have ht : Integrable (fun x => 1 - cdf (law a b) x) (law a b) :=
    (integrable_const (1 : ℝ)).sub hc
  rw [ScalarCDFWeightedIntegral.cdf_weighted_integral_eq_upper (law a b) hi]
  simp_rw [upper_first_moment a b ha hb]
  rw [integral_add (ht.const_mul _) ((boundary_integrable a b ha hb).div_const _),
    integral_const_mul, integral_sub (integrable_const _) hc, integral_const, measureReal_univ_eq_one,
    one_smul, ScalarCDFWeightedIntegral.integral_cdf, integral_div,
    integral_boundary a b ha hb]
  ring

theorem score_eq_beta_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    score (law a b) y =
      a / (a + b) * (1 - 2 * cdf (law (a + 1) b) y) +
      y * (2 * cdf (law a b) y - 1) - 2 * betaRatio a b / (a + b) := by
  letI := BetaLaw.probability a b ha hb
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf (law a b)
    (BetaLaw.integrable_id a b ha hb), BetaLaw.first_moment a b ha hb,
    BetaLaw.lower_first_moment a b ha hb, cdf_weighted_first_moment a b ha hb]
  ring

theorem twice_betaRatio_eq_gamma (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * betaRatio a b =
      Real.Gamma (a + b) * Real.Gamma (a + 1 / 2) * Real.Gamma (b + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (a + b + 1 / 2) * Real.Gamma a * Real.Gamma b) := by
  have hs := add_pos ha hb
  have hroot := Real.sqrt_pos.mpr Real.pi_pos
  have hpow (x : ℝ) : 0 < (2 : ℝ) ^ (1 - 2 * x) := Real.rpow_pos_of_pos two_pos _
  have hdouble (x : ℝ) : Real.Gamma (2 * x) =
      (Real.Gamma x * Real.Gamma (x + 1 / 2)) / ((2 : ℝ) ^ (1 - 2 * x) * Real.sqrt Real.pi) :=
    (eq_div_iff (mul_pos (hpow x) hroot).ne').mpr
      (by simpa only [mul_assoc] using (Real.Gamma_mul_Gamma_add_half x).symm)
  have hp : (2 : ℝ) ^ (1 - 2 * a) * 2 ^ (1 - 2 * b) =
      2 * 2 ^ (1 - 2 * (a + b)) := by
    calc
      _ = (2 : ℝ) ^ (1 + (1 - 2 * (a + b))) := by
        rw [← Real.rpow_add two_pos]
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add two_pos, Real.rpow_one]
  unfold betaRatio beta
  rw [← mul_add, hdouble a, hdouble b, hdouble (a + b)]
  have hhalf : 0 < a + b + 1 / 2 := by linarith
  calc
    _ = (2 * 2 ^ (1 - 2 * (a + b))) /
        (2 ^ (1 - 2 * a) * 2 ^ (1 - 2 * b)) *
        (Real.Gamma (a + b) * Real.Gamma (a + 1 / 2) * Real.Gamma (b + 1 / 2) /
          (Real.sqrt Real.pi * Real.Gamma (a + b + 1 / 2) * Real.Gamma a * Real.Gamma b)) := by
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
        (Real.Gamma_pos_of_pos hs).ne', (Real.Gamma_pos_of_pos hhalf).ne',
        hroot.ne', (hpow a).ne', (hpow b).ne', (hpow (a + b)).ne']
    _ = _ := by rw [hp, div_self (mul_pos two_pos (hpow (a + b))).ne', one_mul]

end

end GeoLean.Statistics.BetaCRPS
