import GeoLean.Statistics.GumbelCRPS

/-!
# Zamo--Naveau Gumbel CRPS reference equation

This module states the zero-shape GEV equation in the source's
`μ - y + σ (C - log 2) - 2 σ Ei(log F(y))` form.  On the negative branch,
`expIntegral` is the convergent integral `∫ t in Iic x, exp t / t`.
-/

namespace GeoLean.Statistics.ZamoNaveauGumbelReference

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open GeneralizedExtremeValueLaw (coordinate law rank)
open GumbelExponentialIntegral (expIntegral)

noncomputable section

/-- The source-faithful zero-shape GEV CRPS expression for an arbitrary observation. -/
def zeroReference (μ σ y : ℝ) : ℝ :=
  μ - y + σ * (Real.eulerMascheroniConstant - Real.log 2) -
    2 * σ * expIntegral (Real.log (cdf (law μ σ 0) y))

/-- The Gumbel CRPS equals the source reference expression for every real observation. -/
theorem score_zero_shape (μ σ y : ℝ) (hσ : 0 < σ) :
    score (law μ σ 0) y = zeroReference μ σ y := by
  have ht : 0 < rank μ σ 0 y := by
    simp only [rank, ite_true]
    exact Real.exp_pos _
  rw [← GeneralizedExtremeValueLaw.coordinate_rank_zero μ σ y hσ,
    GumbelCRPS.score_at_coordinate_zero μ σ hσ ht]
  unfold zeroReference
  rw [GeneralizedExtremeValueLaw.cdf_at_coordinate μ σ 0 hσ ht, Real.log_exp]
  simp only [coordinate, ite_true]
  ring

end

end GeoLean.Statistics.ZamoNaveauGumbelReference
