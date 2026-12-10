import GeoLean.Statistics.GammaCRPS

/-!
# Gamma EMOS in Scheuerer and Möller (2015)

Section 3 gives the shifted-CDF score with a half-shift beta correction.
The mean-variance convention of Eq. (2) uses a positive mean and variance.
-/

namespace GeoLean.Statistics.ScheuererMoellerGammaReference

open ProbabilityTheory (beta beta_pos)
open ContinuousRankedProbabilityScore (cdf score)
open GammaLaw (law)
open MeasureTheory

noncomputable section

def reference (a r y : ℝ) : ℝ :=
  y * (2 * cdf (law a r) y - 1) - a / r * (2 * cdf (law (a + 1) r) y - 1) -
    a / (r * Real.pi) * beta (a + 1 / 2) (1 / 2)

private theorem beta_product (a : ℝ) (ha : 0 < a) :
    a * beta (a + 1 / 2) (1 / 2) * beta (1 / 2) a = Real.pi := by
  unfold beta
  rw [show a + 1 / 2 + 1 / 2 = a + 1 by ring,
    show 1 / 2 + a = a + 1 / 2 by ring, Real.Gamma_add_one ha.ne', Real.Gamma_one_half_eq]
  have hg := (Real.Gamma_pos_of_pos ha).ne'
  have hg' := (Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 by linarith)).ne'
  calc
    _ = (Real.sqrt Real.pi) ^ 2 := by field_simp
    _ = _ := Real.sq_sqrt Real.pi_pos.le

theorem section_three (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    score (law a r) y = reference a r y := by
  have hb := (beta_pos (by norm_num : (0 : ℝ) < 1 / 2) ha).ne'
  have h : 1 / (r * beta (1 / 2) a) = a / (r * Real.pi) * beta (a + 1 / 2) (1 / 2) := by
    apply (div_eq_iff (mul_ne_zero hr.ne' hb)).mpr
    calc
      1 = (a * beta (a + 1 / 2) (1 / 2) * beta (1 / 2) a) / Real.pi := by
        rw [beta_product a ha, div_self Real.pi_ne_zero]
      _ = _ := by field_simp
  rw [GammaCRPS.score_eq_shifted_cdf a r ha hr, h, reference]

theorem mean_variance_gamma_emos (m v : ℝ) (hm : 0 < m) (hv : 0 < v) (y : ℝ) :
    let a := m ^ 2 / v
    let r := m / v
    let F := law a r
    (∫ x, x ∂F) = m ∧ (∫ x, (x - m) ^ 2 ∂F) = v ∧
      score F y = reference a r y := by
  obtain ⟨hmean, hvar⟩ := GammaLaw.moments_from_mean_variance m v hm hv
  exact ⟨hmean, hvar, section_three _ _ (by positivity) (div_pos hm hv) y⟩

end

end GeoLean.Statistics.ScheuererMoellerGammaReference
