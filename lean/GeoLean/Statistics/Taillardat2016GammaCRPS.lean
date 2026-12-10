import GeoLean.Statistics.GammaCRPS

/-!
# Taillardat et al. (2016), Appendix B(e)

For `X ~ Gamma(p, r)`, `p > 0` is dimensionless and `r > 0` is a rate.
If `X` and the real observation `y` have a unit `u`, then `r` has unit
`u⁻¹`, the real density has unit `u⁻¹`, and the score has unit `u`.
The law is concentrated on `(0, ∞)`. The density vanishes below zero,
and its value at zero is multiplied by the observation and contributes zero.
-/

namespace GeoLean.Statistics.Taillardat2016GammaCRPS

open GammaLaw (law density)
open ProbabilityTheory (beta)
open ContinuousRankedProbabilityScore (cdf score)

noncomputable section

/-- The printed Appendix B(e) expression in shape-rate coordinates. -/
def reference (p r y : ℝ) : ℝ :=
  (p / r - y) * (1 - 2 * cdf (law p r) y) +
    2 * (y / r) * density p r y - 1 / (r * beta (1 / 2) p)

theorem appendix_be (p r y : ℝ) (hp : 0 < p) (hr : 0 < r) :
    score (law p r) y = reference p r y := by
  rw [reference, GammaCRPS.score_eq_density p r hp hr y]
  ring

end

end GeoLean.Statistics.Taillardat2016GammaCRPS
