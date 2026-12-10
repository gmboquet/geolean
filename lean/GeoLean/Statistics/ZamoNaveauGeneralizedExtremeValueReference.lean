import GeoLean.Statistics.GeneralizedExtremeValueCRPS

/-!
# The GEV entries cited by Zamo and Naveau (2018), Table 1

The nonzero-shape CRPS is Eq. (9) of Friederichs and Thorarinsdottir
(2012), in the explicit regime `σ > 0`, `ξ ≠ 0`, `ξ < 1`, and printed
support.  Eq. (7) is exposed separately for nonzero and zero shape.
No Gumbel exponential-integral CRPS formula (Eq. (10)) is claimed here.
-/

namespace GeoLean.Statistics.ZamoNaveauGeneralizedExtremeValueReference

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open GeneralizedExtremeValueLaw (coordinate law lowerIncompleteGamma rank)

noncomputable section

/-- Friederichs and Thorarinsdottir Eq. (9), with `Γ_l` represented by the
unnormalised lower incomplete Gamma function. -/
def nonzeroReference (μ σ ξ y : ℝ) : ℝ :=
  let p := cdf (law μ σ ξ) y
  (μ - y - σ / ξ) * (1 - 2 * p) - (σ / ξ) *
    ((2 : ℝ) ^ ξ * Real.Gamma (1 - ξ) - 2 * lowerIncompleteGamma (1 - ξ) (-Real.log p))

/-- Eq. (7) for nonzero shape on the printed support. -/
theorem cdf_nonzero_shape (μ σ ξ y : ℝ) (hσ : 0 < σ) (hξ : ξ ≠ 0)
    (hp : 0 < 1 + ξ * (y - μ) / σ) :
    cdf (law μ σ ξ) y = Real.exp (-((1 + ξ * (y - μ) / σ) ^ (-1 / ξ))) :=
  GeneralizedExtremeValueLaw.cdf_nonzero_of_support μ σ ξ y hσ hξ hp

/-- Eq. (7) in the Gumbel zero-shape limit. -/
theorem cdf_zero_shape (μ σ y : ℝ) (hσ : 0 < σ) :
    cdf (law μ σ 0) y = Real.exp (-Real.exp (-(y - μ) / σ)) :=
  GeneralizedExtremeValueLaw.cdf_zero_shape μ σ y hσ

private theorem score_at_coordinate_reference (μ σ ξ : ℝ) (hσ : 0 < σ)
    (hξ : ξ ≠ 0) (hξ1 : ξ < 1) {t : ℝ} (ht : 0 < t) :
    score (law μ σ ξ) (coordinate μ σ ξ t) = nonzeroReference μ σ ξ (coordinate μ σ ξ t) := by
  rw [GeneralizedExtremeValueCRPS.score_at_coordinate_nonzero μ σ ξ hσ hξ hξ1 ht]
  dsimp [nonzeroReference]
  rw [GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ ξ hσ ht]
  simp only [Real.log_exp, neg_neg]
  have hb : Real.exp (-ξ * Real.log t) = t ^ (-ξ) := by
    rw [Real.rpow_def_of_pos ht]
    congr 1
    ring
  have hc : coordinate μ σ ξ t = (μ - σ / ξ) + (σ / ξ) * t ^ (-ξ) := by
    simp only [coordinate, if_neg hξ, hb]
    ring
  rw [hc]
  ring

/-- The nonzero-shape GEV CRPS formula cited in Table 1, on its full
support and with the first-moment regime made explicit. -/
theorem table_one_gev_nonzero_reference (μ σ ξ y : ℝ) (hσ : 0 < σ)
    (hξ : ξ ≠ 0) (hξ1 : ξ < 1) (hp : 0 < 1 + ξ * (y - μ) / σ) :
    score (law μ σ ξ) y = nonzeroReference μ σ ξ y := by
  have ht : 0 < rank μ σ ξ y := GeneralizedExtremeValueLaw.rank_pos μ σ ξ y hξ hp
  have hy : coordinate μ σ ξ (rank μ σ ξ y) = y :=
    GeneralizedExtremeValueLaw.coordinate_rank μ σ ξ y hσ hξ hp
  rw [← hy]
  exact score_at_coordinate_reference μ σ ξ hσ hξ hξ1 ht

end

end GeoLean.Statistics.ZamoNaveauGeneralizedExtremeValueReference
