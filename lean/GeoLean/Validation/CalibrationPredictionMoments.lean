import GeoLean.Validation.CalibratedPredictionComposition

/-! The selected three-component covariance has a rational Gram witness.
The paired prediction contrast keeps the signed cross terms. -/
namespace GeoLean.Validation.CalibrationPredictionMoments

open MeasureTheory
open scoped ProbabilityTheory
open CalibratedPredictionComposition (Errors)

structure Covariance where
  biasVariance : ℚ
  calibrationVariance : ℚ
  predictionVariance : ℚ
  biasCalibration : ℚ
  biasPrediction : ℚ
  calibrationPrediction : ℚ
  deriving DecidableEq

private def zeroCovariance : Covariance := ⟨0, 0, 0, 0, 0, 0⟩

private def Covariance.add (a b : Covariance) : Covariance :=
  ⟨a.biasVariance + b.biasVariance, a.calibrationVariance + b.calibrationVariance,
    a.predictionVariance + b.predictionVariance, a.biasCalibration + b.biasCalibration,
    a.biasPrediction + b.biasPrediction, a.calibrationPrediction + b.calibrationPrediction⟩

def Covariance.quadratic (original : Covariance) (bias calibration prediction : ℝ) : ℝ :=
  (original.biasVariance : ℝ) * bias ^ 2 + (original.calibrationVariance : ℝ) * calibration ^ 2 +
    (original.predictionVariance : ℝ) * prediction ^ 2 +
    2 * bias * calibration * (original.biasCalibration : ℝ) +
    2 * bias * prediction * (original.biasPrediction : ℝ) +
    2 * calibration * prediction * (original.calibrationPrediction : ℝ)

structure Factor where
  weight : ℚ
  bias : ℚ
  calibration : ℚ
  prediction : ℚ
  deriving DecidableEq

private def Factor.covariance (factor : Factor) : Covariance :=
  ⟨factor.weight * factor.bias ^ 2, factor.weight * factor.calibration ^ 2, factor.weight * factor.prediction ^ 2,
    factor.weight * factor.bias * factor.calibration, factor.weight * factor.bias * factor.prediction,
    factor.weight * factor.calibration * factor.prediction⟩

def gram (factors : List Factor) : Covariance :=
  factors.foldr (fun factor prior => factor.covariance.add prior) zeroCovariance

private theorem Covariance.quadratic_add (a b : Covariance) (x y z : ℝ) :
    (a.add b).quadratic x y z = a.quadratic x y z + b.quadratic x y z := by
  simp [Covariance.quadratic, Covariance.add, Rat.cast_add]
  ring

private theorem Factor.rank_one (factor : Factor) (x y z : ℝ) :
    factor.covariance.quadratic x y z =
      (factor.weight : ℝ) * ((factor.bias : ℝ) * x + (factor.calibration : ℝ) * y +
        (factor.prediction : ℝ) * z) ^ 2 := by
  simp [Covariance.quadratic, Factor.covariance, Rat.cast_mul, Rat.cast_pow]
  ring

theorem gram_nonnegative (factors : List Factor)
    (weights : ∀ factor ∈ factors, 0 ≤ factor.weight) (x y z : ℝ) :
    0 ≤ (gram factors).quadratic x y z := by
  induction factors with
  | nil => simp [gram, zeroCovariance, Covariance.quadratic]
  | cons first rest ih =>
    have weight : (0 : ℝ) ≤ first.weight := by exact_mod_cast weights first List.mem_cons_self
    have restWeights : ∀ factor ∈ rest, 0 ≤ factor.weight :=
      fun factor enrolled => weights factor (List.mem_cons_of_mem _ enrolled)
    change 0 ≤ (first.covariance.add (gram rest)).quadratic x y z
    rw [Covariance.quadratic_add, Factor.rank_one]
    exact add_nonneg (mul_nonneg weight (sq_nonneg _)) (ih restWeights)

structure Moments where
  calibrationLoading : ℚ
  predictionLoading : ℚ
  covariance : Covariance
  factors : List Factor
  deriving DecidableEq

def Moments.Valid (original : Moments) : Prop :=
  original.covariance = gram original.factors ∧ ∀ factor ∈ original.factors, 0 ≤ factor.weight

instance (original : Moments) : Decidable original.Valid := by
  unfold Moments.Valid
  infer_instance

def Moments.variance (original : Moments) : ℚ :=
  let delta := original.predictionLoading - original.calibrationLoading
  delta ^ 2 * original.covariance.biasVariance +
    original.covariance.predictionVariance + original.covariance.calibrationVariance -
    2 * original.covariance.calibrationPrediction +
    2 * delta * (original.covariance.biasPrediction - original.covariance.biasCalibration)

theorem Moments.variance_quadratic (original : Moments) :
    (original.variance : ℝ) =
      original.covariance.quadratic ((original.predictionLoading : ℝ) - original.calibrationLoading) (-1) 1 := by
  simp [Moments.variance, Covariance.quadratic, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub]
  ring

theorem Moments.nonnegative (original : Moments) (valid : original.Valid) (x y z : ℝ) :
    0 ≤ original.covariance.quadratic x y z := by
  rw [valid.1]
  exact gram_nonnegative original.factors valid.2 x y z

theorem Moments.variance_nonnegative (original : Moments) (valid : original.Valid) : 0 ≤ original.variance := by
  have bound := original.nonnegative valid ((original.predictionLoading : ℝ) - original.calibrationLoading) (-1) 1
  rw [← original.variance_quadratic] at bound
  exact_mod_cast bound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Meaning (original : Moments) (errors : Errors Ω) (μ : Measure Ω) : Prop where
  calibrated_loading : errors.calibrationLoading = original.calibrationLoading
  predicted_loading : errors.predictionLoading = original.predictionLoading
  bias_mem : MemLp errors.sharedBias 2 μ
  calibration_mem : MemLp errors.calibrationResidual 2 μ
  prediction_mem : MemLp errors.predictionResidual 2 μ
  bias_variance : Var[errors.sharedBias; μ] = original.covariance.biasVariance
  calibration_variance : Var[errors.calibrationResidual; μ] = original.covariance.calibrationVariance
  prediction_variance : Var[errors.predictionResidual; μ] = original.covariance.predictionVariance
  bias_calibration : cov[errors.sharedBias, errors.calibrationResidual; μ] = original.covariance.biasCalibration
  bias_prediction : cov[errors.sharedBias, errors.predictionResidual; μ] = original.covariance.biasPrediction
  calibration_prediction : cov[errors.predictionResidual, errors.calibrationResidual; μ] =
    original.covariance.calibrationPrediction

theorem Meaning.contrast_variance [IsFiniteMeasure μ] {original : Moments} {errors : Errors Ω}
    (interpreted : Meaning original errors μ) : Var[errors.contrast; μ] = (original.variance : ℝ) := by
  rw [errors.contrast_variance interpreted.bias_mem interpreted.calibration_mem interpreted.prediction_mem]
  simp [Moments.variance, Errors.loadingDifference, interpreted.calibrated_loading, interpreted.predicted_loading,
    interpreted.bias_variance, interpreted.calibration_variance, interpreted.prediction_variance,
    interpreted.bias_calibration, interpreted.bias_prediction, interpreted.calibration_prediction,
    Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub]

#print axioms gram_nonnegative
#print axioms Moments.variance_nonnegative
#print axioms Meaning.contrast_variance

end GeoLean.Validation.CalibrationPredictionMoments
