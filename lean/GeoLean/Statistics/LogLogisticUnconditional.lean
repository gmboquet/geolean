import GeoLean.Statistics.LogLogisticHypergeometricBridge

/-!
# Unconditional printed CRPS formula for the log-logistic law

This module only composes the complete-moment bridges with the independently
proved hypergeometric truncated-moment bridge.  It introduces no analytic
hypotheses and uses the original `LogLogisticCRPS.reference` expression.
-/

namespace GeoLean.Statistics.LogLogisticUnconditional

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score)
open LogLogisticLaw (law)

noncomputable section

/-- The three fields of `LogLogisticCRPS.AnalyticBridges`, discharged by the
proved complete-moment and hypergeometric bridge theorems. -/
def analyticBridges (a b : ℝ) (ha : 0 < a) (hb : 1 < b) :
    LogLogisticCRPS.AnalyticBridges a b where
  first_moment := LogLogisticAnalyticBridges.first_moment a b ha hb
  cdf_weighted_first_moment :=
    LogLogisticAnalyticBridges.cdf_weighted_first_moment a b ha hb
  lower_first_moment_of_pos := fun {y} hy =>
    LogLogisticHypergeometricBridge.lower_first_moment_of_pos a b y ha hb hy

/-- The unconditional printed Appendix B(i) formula for a positive observation. -/
theorem score_eq_reference_of_pos (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hy : 0 < y) :
    score (law a b) y = LogLogisticCRPS.reference a b y :=
  LogLogisticCRPS.score_eq_reference_of_pos a b y ha hb hy (analyticBridges a b ha hb)

/-- The unconditional printed Appendix B(i) formula on its nonnegative regime. -/
theorem score_eq_reference_of_nonneg (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hy : 0 ≤ y) :
    score (law a b) y = LogLogisticCRPS.reference a b y :=
  LogLogisticCRPS.score_eq_reference_of_nonneg a b y ha hb hy (analyticBridges a b ha hb)

#print axioms analyticBridges
#print axioms score_eq_reference_of_pos
#print axioms score_eq_reference_of_nonneg

end

end GeoLean.Statistics.LogLogisticUnconditional
