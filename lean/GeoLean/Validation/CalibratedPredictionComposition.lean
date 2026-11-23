import Mathlib.Probability.Moments.Variance

/-! Calibrated and predicted errors share the same signed instrumental
bias and joint law. The paired contrast retains residual correlation. -/
namespace GeoLean.Validation.CalibratedPredictionComposition

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

structure Errors (Ω : Type*) where
  sharedBias : Ω → ℝ
  calibrationResidual : Ω → ℝ
  predictionResidual : Ω → ℝ
  calibrationLoading : ℝ
  predictionLoading : ℝ

def Errors.loadingDifference (errors : Errors Ω) : ℝ :=
  errors.predictionLoading - errors.calibrationLoading

def Errors.calibration (errors : Errors Ω) : Ω → ℝ :=
  errors.calibrationLoading • errors.sharedBias + errors.calibrationResidual

def Errors.prediction (errors : Errors Ω) : Ω → ℝ :=
  errors.predictionLoading • errors.sharedBias + errors.predictionResidual

def Errors.contrast (errors : Errors Ω) : Ω → ℝ :=
  errors.prediction - errors.calibration

theorem Errors.contrast_eq (errors : Errors Ω) :
    errors.contrast =
      errors.loadingDifference • errors.sharedBias + (errors.predictionResidual - errors.calibrationResidual) := by
  funext sample
  simp only [Errors.contrast, Errors.prediction, Errors.calibration, Errors.loadingDifference,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Errors.cancel_equal_loadings (errors : Errors Ω)
    (equal : errors.predictionLoading = errors.calibrationLoading) :
    errors.contrast = errors.predictionResidual - errors.calibrationResidual := by
  rw [errors.contrast_eq]
  simp [Errors.loadingDifference, equal]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Both bias-to-residual covariances and the paired residual covariance
are evaluated on the original joint law. -/
theorem Errors.contrast_variance (errors : Errors Ω) (bias : MemLp errors.sharedBias 2 μ)
    (calibration : MemLp errors.calibrationResidual 2 μ) (prediction : MemLp errors.predictionResidual 2 μ) :
    Var[errors.contrast; μ] =
      errors.loadingDifference ^ 2 * Var[errors.sharedBias; μ] +
      Var[errors.predictionResidual; μ] + Var[errors.calibrationResidual; μ] -
        2 * cov[errors.predictionResidual, errors.calibrationResidual; μ] +
        2 * errors.loadingDifference *
          (cov[errors.sharedBias, errors.predictionResidual; μ] - cov[errors.sharedBias, errors.calibrationResidual; μ]) := by
  rw [errors.contrast_eq, variance_add (bias.const_smul errors.loadingDifference) (prediction.sub calibration),
    variance_smul, covariance_smul_left, covariance_sub_right bias prediction calibration,
    variance_sub prediction calibration]
  ring

theorem Errors.variance_equal_loadings (errors : Errors Ω)
    (equal : errors.predictionLoading = errors.calibrationLoading)
    (calibration : MemLp errors.calibrationResidual 2 μ) (prediction : MemLp errors.predictionResidual 2 μ) :
    Var[errors.contrast; μ] = Var[errors.predictionResidual; μ] -
      2 * cov[errors.predictionResidual, errors.calibrationResidual; μ] + Var[errors.calibrationResidual; μ] := by
  rw [errors.cancel_equal_loadings equal, variance_sub prediction calibration]

#print axioms Errors.contrast_eq
#print axioms Errors.cancel_equal_loadings
#print axioms Errors.contrast_variance
#print axioms Errors.variance_equal_loadings

end GeoLean.Validation.CalibratedPredictionComposition
