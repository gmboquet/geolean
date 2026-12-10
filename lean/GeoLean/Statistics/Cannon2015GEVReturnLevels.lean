import GeoLean.Statistics.GEVReturnLevel
import GeoLean.Statistics.GEVVariance
import GeoLean.Statistics.BetaLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cannon et al. (2015), Appendix B

The paper uses the hydroclimatological shape parameter κ, with the
heavy upper tail for κ < 0. The shared GEV law uses the opposite
shape. A return period converts to a one-block exceedance probability.
The beta penalty conversion is for the related stationary GEVcdn
objective, when its additional network-weight penalty is inactive.
-/

namespace GeoLean.Statistics.Cannon2015GEVReturnLevels

open MeasureTheory Filter Set
open scoped BigOperators Topology ProbabilityTheory

noncomputable section

def appendixLaw (μ σ κ : ℝ) : Measure ℝ :=
  GeneralizedExtremeValueLaw.law μ σ (-κ)

def supportTerm (μ σ κ y : ℝ) : ℝ := 1 - κ * (y - μ) / σ

/-- The expressions printed in Eq. (B1), on the interior support. -/
def appendixDensity (μ σ κ y : ℝ) : ℝ :=
  if κ = 0 then (1 / σ) * Real.exp (-(y - μ) / σ) * Real.exp (-Real.exp (-(y - μ) / σ))
  else (1 / σ) * (supportTerm μ σ κ y) ^ ((1 - κ) / κ) *
    Real.exp (-((supportTerm μ σ κ y) ^ (1 / κ)))

theorem appendix_b2_nonzero (μ σ κ y : ℝ) (hσ : 0 < σ) (hκ : κ ≠ 0)
    (hy : 0 < supportTerm μ σ κ y) :
    ProbabilityTheory.cdf (appendixLaw μ σ κ) y =
      Real.exp (-((supportTerm μ σ κ y) ^ (1 / κ))) := by
  have ht : 1 + (-κ) * (y - μ) / σ = supportTerm μ σ κ y := by
    unfold supportTerm
    ring
  rw [appendixLaw, ProbabilityTheory.cdf_eq_real]
  change ContinuousRankedProbabilityScore.cdf (GeneralizedExtremeValueLaw.law μ σ (-κ)) y = _
  rw [GeneralizedExtremeValueLaw.cdf_nonzero_of_support μ σ (-κ) y hσ
    (neg_ne_zero.mpr hκ) (ht.symm ▸ hy), ht]
  simp

theorem appendix_b2_zero (μ σ y : ℝ) (hσ : 0 < σ) :
    ProbabilityTheory.cdf (appendixLaw μ σ 0) y = Real.exp (-Real.exp (-(y - μ) / σ)) := by
  rw [appendixLaw, ProbabilityTheory.cdf_eq_real, neg_zero]
  exact GeneralizedExtremeValueLaw.cdf_zero_shape μ σ y hσ

private theorem supportTerm_hasDerivAt (μ σ κ y : ℝ) :
    HasDerivAt (supportTerm μ σ κ) (-κ / σ) y := by
  have ht := ((((hasDerivAt_id y).sub_const μ).const_mul κ).div_const σ).const_sub 1
  simpa [supportTerm, div_eq_mul_inv] using ht

theorem appendix_b1_nonzero (μ σ κ y : ℝ) (hσ : 0 < σ) (hκ : κ ≠ 0)
    (hy : 0 < supportTerm μ σ κ y) :
    HasDerivAt (ProbabilityTheory.cdf (appendixLaw μ σ κ)) (appendixDensity μ σ κ y) y := by
  have hs := supportTerm_hasDerivAt μ σ κ y
  have hd := ((hs.rpow_const (p := 1 / κ) (Or.inl hy.ne')).neg).exp
  simp only [Pi.neg_apply] at hd
  have ht : ∀ᶠ z in 𝓝 y, 0 < supportTerm μ σ κ z :=
    hs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hy)
  have he := ht.mono (fun z hz => appendix_b2_nonzero μ σ κ z hσ hκ hz)
  convert hd.congr_of_eventuallyEq he using 1
  rw [appendixDensity, if_neg hκ, show 1 / κ - 1 = (1 - κ) / κ by field_simp [hκ]]
  field_simp [hσ.ne', hκ]

theorem appendix_b1_zero (μ σ y : ℝ) (hσ : 0 < σ) :
    HasDerivAt (ProbabilityTheory.cdf (appendixLaw μ σ 0)) (appendixDensity μ σ 0 y) y := by
  have he : (fun z => ProbabilityTheory.cdf (appendixLaw μ σ 0) z) =
      fun z => Real.exp (-Real.exp (-(z - μ) / σ)) := by
    funext z
    exact appendix_b2_zero μ σ z hσ
  change HasDerivAt (fun z => ProbabilityTheory.cdf (appendixLaw μ σ 0) z) _ y
  rw [he]
  have hd := ((((hasDerivAt_id y).sub_const μ).neg.div_const σ).exp.neg).exp
  simp only [Pi.neg_apply, id_eq] at hd
  convert hd using 1
  simp [appendixDensity]
  ring

/-- Eq. (B3), before assigning a particular return period. -/
def appendixQuantile (μ σ κ p : ℝ) : ℝ :=
  if κ = 0 then μ - σ * Real.log (-Real.log p)
  else μ + (σ / κ) * (1 - (-Real.log p) ^ κ)

theorem appendix_b3 (μ σ κ p : ℝ) (hσ : 0 < σ) (hp₀ : 0 < p) (hp₁ : p < 1) :
    RealLawQuantile.quantile (appendixLaw μ σ κ) p = appendixQuantile μ σ κ p := by
  unfold appendixLaw
  rw [GEVReturnLevel.quantile_eq_coordinate μ σ (-κ) p hσ hp₀ hp₁]
  have ht : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp₀ hp₁)
  by_cases hκ : κ = 0
  · subst κ
    simp [GeneralizedExtremeValueLaw.coordinate, appendixQuantile, sub_eq_add_neg]
  · simp only [GeneralizedExtremeValueLaw.coordinate, appendixQuantile, neg_eq_zero, hκ, if_false, neg_neg]
    rw [Real.rpow_def_of_pos ht, mul_comm κ, div_neg]
    ring

theorem twenty_year_exceedance (μ σ κ : ℝ) (hσ : 0 < σ) :
    (appendixLaw μ σ κ).real (Ioi (appendixQuantile μ σ κ (19 / 20))) = 1 / 20 := by
  have hx := GEVReturnLevel.exceedance_at_returnLevel μ σ (-κ) 20 hσ (by norm_num)
  unfold GEVReturnLevel.returnLevel GEVReturnLevel.nonexceedance at hx
  norm_num at hx
  have hq := appendix_b3 μ σ κ (19 / 20) hσ (by norm_num) (by norm_num)
  unfold appendixLaw at hq ⊢
  rw [← hq]
  simpa using hx

theorem appendix_b_variance (μ σ κ : ℝ) (hκ : κ ≠ 0) (h : -(1 / 2 : ℝ) < κ) :
    Var[(fun x : ℝ => x); appendixLaw μ σ κ] =
      (σ / κ) ^ 2 * (Real.Gamma (1 + 2 * κ) - Real.Gamma (1 + κ) ^ 2) := by
  rw [appendixLaw, GEVVariance.variance_nonzero μ σ (-κ) (neg_ne_zero.mpr hκ) (by linarith),
    div_neg, neg_sq, show 1 - 2 * (-κ) = 1 + 2 * κ by ring, sub_neg_eq_add]

theorem appendix_density_pos (μ σ κ y : ℝ) (hσ : 0 < σ)
    (h : κ ≠ 0 → 0 < supportTerm μ σ κ y) : 0 < appendixDensity μ σ κ y := by
  by_cases hκ : κ = 0
  · rw [appendixDensity, if_pos hκ]
    positivity
  · rw [appendixDensity, if_neg hκ]
    exact mul_pos (mul_pos (div_pos one_pos hσ) (Real.rpow_pos_of_pos (h hκ) _)) (Real.exp_pos _)

def hydroShapePrior (κ : ℝ) : ℝ :=
  BetaLaw.density (447 / 10) (711 / 10) (κ + 1 / 2)

def conventionalShapePrior (ξ : ℝ) : ℝ :=
  BetaLaw.density (711 / 10) (447 / 10) (ξ + 1 / 2)

theorem shape_prior_changes_sign_and_swaps_shapes (κ : ℝ)
    (h₀ : -(1 / 2 : ℝ) < κ) (h₁ : κ < 1 / 2) :
    hydroShapePrior κ = conventionalShapePrior (-κ) := by
  unfold hydroShapePrior conventionalShapePrior BetaLaw.density ProbabilityTheory.betaPDFReal
  rw [if_pos ⟨by linarith, by linarith⟩, if_pos ⟨by linarith, by linarith⟩]
  have ha : 1 - (κ + 1 / 2) = -κ + 1 / 2 := by ring
  have hb : 1 - (-κ + 1 / 2) = κ + 1 / 2 := by ring
  rw [ha, hb]
  unfold ProbabilityTheory.beta
  rw [add_comm (711 / 10 : ℝ), mul_comm (Real.Gamma (711 / 10))]
  ring

/-- Interior-support stationary loss, interpreted at positive densities and prior. -/
def stationaryPenalizedLoss {Index : Type*} [Fintype Index] (sample : Index → ℝ)
    (μ σ κ : ℝ) : ℝ :=
  -(∑ i, Real.log (appendixDensity μ σ κ (sample i))) - Real.log (hydroShapePrior κ)

theorem stationary_penalty_eq_archived_form {Index : Type*} [Fintype Index] [Nonempty Index]
    (sample : Index → ℝ) (μ σ κ : ℝ) (h₀ : -(1 / 2 : ℝ) < κ) (h₁ : κ < 1 / 2) :
    stationaryPenalizedLoss sample μ σ κ =
      -(∑ i, Real.log (appendixDensity μ σ κ (sample i))) -
        (𝔼 _i : Index, Real.log (conventionalShapePrior (-κ))) := by
  rw [Fintype.expect_const, stationaryPenalizedLoss, shape_prior_changes_sign_and_swaps_shapes κ h₀ h₁]

end

end GeoLean.Statistics.Cannon2015GEVReturnLevels
