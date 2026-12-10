import GeoLean.Statistics.ProperScoreComposition
import GeoLean.Statistics.AffineErrorMoments

/-!
# Proper squared scores for transformed observations

The forecast predicts each feature's expectation. Under a probability law
with square-integrable features, the excess expected score is an exact
weighted sum of squared discrepancies between feature means.
-/

namespace GeoLean.Statistics.SquaredFeatureScore

open MeasureTheory ProbabilityTheory
open ProperScoreComposition
open scoped BigOperators ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

def squared (feature : X → ℝ) : Score X :=
  fun P x => (feature x - ∫ z, feature z ∂P) ^ 2

theorem integrable_squared (feature : X → ℝ) (P Q : Measure X)
    [IsProbabilityMeasure Q] (hq : MemLp feature 2 Q) :
    Integrable (squared feature P) Q :=
  (hq.sub (memLp_const (∫ z, feature z ∂P))).integrable_sq

theorem expected_squared (feature : X → ℝ) (P Q : Measure X)
    [IsProbabilityMeasure Q] (hq : MemLp feature 2 Q) :
    (∫ x, squared feature P x ∂Q) =
      variance feature Q + ((∫ x, feature x ∂Q) - ∫ x, feature x ∂P) ^ 2 := by
  have h := AffineErrorMoments.mse_eq_variance_add_mean_sq hq
    (memLp_const (∫ z, feature z ∂P) : MemLp (fun _ : X => ∫ z, feature z ∂P) 2 Q)
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  rw [show feature - (fun _ => ∫ z, feature z ∂P) =
      (fun x => feature x - ∫ z, feature z ∂P) from rfl,
    variance_sub_const hq.aestronglyMeasurable] at h
  exact h

variable {J : Type*} [Fintype J]

def admissible (feature : J → X → ℝ) : Set (Measure X) :=
  {P | IsProbabilityMeasure P ∧ ∀ j, MemLp (feature j) 2 P}

def score (feature : J → X → ℝ) (weight : J → ℝ) : Score X :=
  aggregate (fun j => squared (feature j)) weight

theorem score_proper (feature : J → X → ℝ) (weight : J → ℝ)
    (hw : ∀ j, 0 ≤ weight j) :
    ProperOn (score feature weight) (admissible feature) := by
  apply proper_aggregate _ _ _ _ hw
  intro j
  refine ⟨?_, ?_⟩
  · intro P _ Q hQ
    letI : IsProbabilityMeasure Q := hQ.1
    exact integrable_squared _ P Q (hQ.2 j)
  · intro P _ Q hQ
    letI : IsProbabilityMeasure Q := hQ.1
    rw [expected_squared _ Q Q (hQ.2 j), expected_squared _ P Q (hQ.2 j)]
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem expected_score_gap (feature : J → X → ℝ) (weight : J → ℝ) (P Q : Measure X)
    (hQ : Q ∈ admissible feature) :
    (∫ x, score feature weight P x ∂Q) - (∫ x, score feature weight Q x ∂Q) =
      ∑ j, weight j * ((∫ x, feature j x ∂Q) - ∫ x, feature j x ∂P) ^ 2 := by
  letI : IsProbabilityMeasure Q := hQ.1
  unfold score
  rw [expected_aggregate _ _ P Q (fun j => integrable_squared _ P Q (hQ.2 j)),
    expected_aggregate _ _ Q Q (fun j => integrable_squared _ Q Q (hQ.2 j)),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [expected_squared _ P Q (hQ.2 j), expected_squared _ Q Q (hQ.2 j)]
  ring

/-- A certified error in a forecast feature mean bounds the error in its squared score. -/
theorem squared_mean_perturbation (observed exactMean approximateMean error : ℝ)
    (herror : |approximateMean - exactMean| ≤ error) :
    |(observed - approximateMean) ^ 2 - (observed - exactMean) ^ 2| ≤
      2 * |observed - exactMean| * error + error ^ 2 := by
  let residual := observed - exactMean
  let change := approximateMean - exactMean
  have hexpand : (observed - approximateMean) ^ 2 - (observed - exactMean) ^ 2 =
      -2 * residual * change + change ^ 2 := by unfold residual change; ring
  rw [hexpand]
  calc
    _ ≤ |-2 * residual * change| + |change ^ 2| := abs_add_le _ _
    _ = 2 * |residual| * |change| + |change| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]; norm_num
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left herror (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) herror 2)

/-- Exact distribution for an equally weighted finite ensemble. -/
def ensemble {M : Type*} [Fintype M] (sample : M → X) : Measure X :=
  (Fintype.card M : ℝ≥0∞)⁻¹ • ∑ m, Measure.dirac (sample m)

theorem integral_ensemble [MeasurableSingletonClass X] {M : Type*} [Fintype M]
    (sample : M → X) (feature : X → ℝ) :
    (∫ x, feature x ∂ensemble sample) = (∑ m, feature (sample m)) / Fintype.card M := by
  rw [ensemble, integral_smul_measure, integral_finset_sum_measure]
  · simp [div_eq_mul_inv, mul_comm]
  · exact fun _ _ => integrable_dirac (by simp)

end

end GeoLean.Statistics.SquaredFeatureScore
