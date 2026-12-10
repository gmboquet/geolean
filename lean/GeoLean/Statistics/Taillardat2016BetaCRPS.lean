import GeoLean.Statistics.BetaCRPS

/-!
# Taillardat et al. (2016), Appendix B(f)

The published beta score uses a Gamma-function representation of the
mean absolute-difference correction.
-/

namespace GeoLean.Statistics.Taillardat2016BetaCRPS

open ContinuousRankedProbabilityScore (cdf score)
open BetaLaw (law)

noncomputable section

def reference (p q y : ℝ) : ℝ :=
  p / (p + q) * (1 - 2 * cdf (law (p + 1) q) y) -
    y * (1 - 2 * cdf (law p q) y) -
    1 / (p + q) *
      (Real.Gamma (p + q) * Real.Gamma (p + 1 / 2) * Real.Gamma (q + 1 / 2) /
        (Real.sqrt Real.pi * Real.Gamma (p + q + 1 / 2) * Real.Gamma p * Real.Gamma q))

theorem appendix_bf (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (y : ℝ) :
    score (law p q) y = reference p q y := by
  rw [BetaCRPS.score_eq_beta_ratio p q hp hq, reference,
    show 2 * BetaCRPS.betaRatio p q / (p + q) =
      1 / (p + q) * (2 * BetaCRPS.betaRatio p q) by ring,
    BetaCRPS.twice_betaRatio_eq_gamma p q hp hq]
  ring

end

end GeoLean.Statistics.Taillardat2016BetaCRPS
