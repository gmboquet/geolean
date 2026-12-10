import GeoLean.Statistics.LogisticCRPS

/-!
# Taillardat et al. (2016), Appendix B(g)

For `X ~ Logis(μ, s)` with `s > 0`, `μ`, `X`, and the real observation
`y` have a common unit `u`; `s` also has unit `u`, the real density has
unit `u⁻¹`, and the score has unit `u`.  The support is the whole real
line.  With `ω = (y - μ) / s`, the printed score is
`s * (2 * log (1 + exp ω) - 1 - ω)`.
-/

namespace GeoLean.Statistics.Taillardat2016LogisticCRPS

open LogisticLaw (law)
open ContinuousRankedProbabilityScore (score)

noncomputable section

/-- The standardized observation in Appendix B(g). -/
def omega (μ s y : ℝ) : ℝ := (y - μ) / s

/-- The printed Appendix B(g) expression in location-scale coordinates. -/
def reference (μ s y : ℝ) : ℝ :=
  s * (2 * Real.log (1 + Real.exp (omega μ s y)) - 1 - omega μ s y)

theorem appendix_bg (μ s y : ℝ) (hs : 0 < s) :
    score (law μ s) y = reference μ s y := by
  rw [reference, omega, LogisticCRPS.score_eq_logistic_formula μ s hs y]
  rfl

end

end GeoLean.Statistics.Taillardat2016LogisticCRPS
