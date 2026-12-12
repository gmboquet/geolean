import GeoLean.Statistics.TRiPSPoisson

/-!
# Sampling probability in equation (2.4)

`detectionProbability lambda duration` is `1 - exp (-(lambda * duration))`.
The monotonicity results separate hypotheses on rate and duration; no empirical
sampling-rate estimate or confidence coverage is assumed.
-/

namespace GeoLean.Statistics.TRiPSSamplingProbability

noncomputable section

/-- Probability of at least one Poisson sampling event in a stage. -/
def detectionProbability (lambda duration : ℝ) : ℝ :=
  1 - Real.exp (-(lambda * duration))

lemma detectionProbability_eq_zeroTruncatedDenominator (lambda duration : ℝ) :
    detectionProbability lambda duration = 1 - Real.exp (-(lambda * duration)) := rfl

lemma detectionProbability_lt_one (lambda duration : ℝ) :
    detectionProbability lambda duration < 1 := by
  unfold detectionProbability
  have h := Real.exp_pos (-(lambda * duration))
  linarith

lemma detectionProbability_nonneg {lambda duration : ℝ}
    (hlambda : 0 ≤ lambda) (hduration : 0 ≤ duration) :
    0 ≤ detectionProbability lambda duration := by
  unfold detectionProbability
  have hμ : 0 ≤ lambda * duration := mul_nonneg hlambda hduration
  have h : Real.exp (-(lambda * duration)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hμ)
  linarith

lemma detectionProbability_le_one {lambda duration : ℝ}
    (hlambda : 0 ≤ lambda) (hduration : 0 ≤ duration) :
    detectionProbability lambda duration ≤ 1 :=
  (detectionProbability_lt_one lambda duration).le

lemma detectionProbability_pos {lambda duration : ℝ}
    (hlambda : 0 < lambda) (hduration : 0 < duration) :
    0 < detectionProbability lambda duration := by
  exact GeoLean.Statistics.TRiPSPoisson.one_sub_exp_neg_pos
    (mul_pos hlambda hduration)

lemma detectionProbability_zero_of_rate_zero (duration : ℝ) :
    detectionProbability 0 duration = 0 := by
  simp [detectionProbability]

lemma detectionProbability_zero_of_duration_zero (lambda : ℝ) :
    detectionProbability lambda 0 = 0 := by
  simp [detectionProbability]

lemma detectionProbability_monotone_lambda {duration : ℝ}
    (hduration : 0 ≤ duration) {lambda₁ lambda₂ : ℝ} (h : lambda₁ ≤ lambda₂) :
    detectionProbability lambda₁ duration ≤ detectionProbability lambda₂ duration := by
  unfold detectionProbability
  have hμ : lambda₁ * duration ≤ lambda₂ * duration :=
    mul_le_mul_of_nonneg_right h hduration
  have he : Real.exp (-(lambda₂ * duration)) ≤ Real.exp (-(lambda₁ * duration)) :=
    Real.exp_le_exp.mpr (neg_le_neg hμ)
  linarith

lemma detectionProbability_strictMono_lambda {duration : ℝ}
    (hduration : 0 < duration) {lambda₁ lambda₂ : ℝ} (h : lambda₁ < lambda₂) :
    detectionProbability lambda₁ duration < detectionProbability lambda₂ duration := by
  unfold detectionProbability
  have hμ : lambda₁ * duration < lambda₂ * duration :=
    mul_lt_mul_of_pos_right h hduration
  have he : Real.exp (-(lambda₂ * duration)) < Real.exp (-(lambda₁ * duration)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hμ)
  linarith

lemma detectionProbability_monotone_duration {lambda : ℝ}
    (hlambda : 0 ≤ lambda) {duration₁ duration₂ : ℝ} (h : duration₁ ≤ duration₂) :
    detectionProbability lambda duration₁ ≤ detectionProbability lambda duration₂ := by
  unfold detectionProbability
  have hμ : lambda * duration₁ ≤ lambda * duration₂ :=
    mul_le_mul_of_nonneg_left h hlambda
  have he : Real.exp (-(lambda * duration₂)) ≤ Real.exp (-(lambda * duration₁)) :=
    Real.exp_le_exp.mpr (neg_le_neg hμ)
  linarith

lemma detectionProbability_strictMono_duration {lambda : ℝ}
    (hlambda : 0 < lambda) {duration₁ duration₂ : ℝ} (h : duration₁ < duration₂) :
    detectionProbability lambda duration₁ < detectionProbability lambda duration₂ := by
  unfold detectionProbability
  have hμ : lambda * duration₁ < lambda * duration₂ :=
    mul_lt_mul_of_pos_left h hlambda
  have he : Real.exp (-(lambda * duration₂)) < Real.exp (-(lambda * duration₁)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hμ)
  linarith

/-- Concrete nonvacuity, using only the source formula. -/
example : 0 < detectionProbability 1 2 := by
  exact detectionProbability_pos zero_lt_one zero_lt_two

example : detectionProbability 0 2 < detectionProbability 1 2 := by
  exact detectionProbability_strictMono_lambda zero_lt_two zero_lt_one

end

end GeoLean.Statistics.TRiPSSamplingProbability
