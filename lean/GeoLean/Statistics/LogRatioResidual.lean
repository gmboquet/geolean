import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Log-transformed residuals and positive unit changes -/

namespace GeoLean.Statistics.LogRatioResidual

theorem log_sub_eq_log_ratio {observed predicted : ℝ} (ho : 0 < observed)
    (hp : 0 < predicted) :
    Real.log predicted - Real.log observed = Real.log (predicted / observed) :=
  (Real.log_div hp.ne' ho.ne').symm

theorem log_residual_mul {observed predicted units : ℝ} (ho : 0 < observed)
    (hp : 0 < predicted) (hu : 0 < units) :
    Real.log (units * predicted) - Real.log (units * observed) =
      Real.log predicted - Real.log observed := by
  rw [Real.log_mul hu.ne' hp.ne', Real.log_mul hu.ne' ho.ne', add_sub_add_left_eq_sub]

end GeoLean.Statistics.LogRatioResidual
