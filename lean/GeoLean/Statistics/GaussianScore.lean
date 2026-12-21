import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian mixture densities and logarithmic scores on one observation scale.
The observation law, the variance and the weights must be justified separately. -/

namespace GeoLean.Statistics.GaussianScore

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

theorem gaussianPDFReal_from_standard_deviation (mean observed : ℝ) {sigma : ℝ≥0}
    (positive : 0 < sigma) :
    gaussianPDFReal mean (sigma ^ 2) observed =
      Real.exp (-((observed - mean) / (sigma : ℝ)) ^ 2 / 2) /
        ((sigma : ℝ) * Real.sqrt (2 * Real.pi)) := by
  have sigmaPositive : (0 : ℝ) < sigma := by exact_mod_cast positive
  have exponent : -(observed - mean) ^ 2 / (2 * (sigma : ℝ) ^ 2) =
      -((observed - mean) / (sigma : ℝ)) ^ 2 / 2 := by
    rw [div_pow]
    field_simp
  rw [gaussianPDFReal, NNReal.coe_pow, exponent,
    show 2 * Real.pi * (sigma : ℝ) ^ 2 = (sigma : ℝ) ^ 2 * (2 * Real.pi) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq sigmaPositive.le]
  simp only [div_eq_mul_inv, mul_comm]

variable {Bin : Type*}

section Density

variable [Fintype Bin]

noncomputable def density (age weight : Bin → ℝ) (variance : ℝ≥0) (observed : ℝ) : ℝ :=
  ∑ bin, weight bin * gaussianPDFReal (age bin) variance observed

theorem density_integrable (age weight : Bin → ℝ) (variance : ℝ≥0) :
    Integrable (density age weight variance) := by
  apply integrable_finset_sum
  intro bin _
  exact (integrable_gaussianPDFReal (age bin) variance).const_mul (weight bin)

theorem density_integral_eq_one (age weight : Bin → ℝ) {variance : ℝ≥0}
    (nonzero : variance ≠ 0) (normalized : ∑ bin, weight bin = 1) :
    (∫ y, density age weight variance y) = 1 := by
  unfold density
  rw [integral_finset_sum Finset.univ
    (fun bin _ => (integrable_gaussianPDFReal (age bin) variance).const_mul (weight bin))]
  simpa only [integral_const_mul, integral_gaussianPDFReal_eq_one _ nonzero, mul_one] using normalized

theorem density_pos (age weight : Bin → ℝ) {variance : ℝ≥0} (observed : ℝ)
    (nonzero : variance ≠ 0) (nonnegative : ∀ bin, 0 ≤ weight bin)
    (positive : ∃ bin, 0 < weight bin) :
    0 < density age weight variance observed := by
  unfold density
  apply (Finset.sum_pos_iff_of_nonneg fun bin _ =>
    mul_nonneg (nonnegative bin) (gaussianPDFReal_nonneg _ _ _)).mpr
  obtain ⟨bin, used⟩ := positive
  exact ⟨bin, Finset.mem_univ _, mul_pos used (gaussianPDFReal_pos _ _ _ nonzero)⟩

end Density

/-- A common log shift leaves the exact predictive sum unchanged after
restoring its factor. Implementations use the maximum active term as shift. -/
theorem shifted_exponential_sum (terms : Finset Bin) (logTerm : Bin → ℝ) (shift : ℝ) :
    ∑ bin ∈ terms, Real.exp (logTerm bin) =
      Real.exp shift * ∑ bin ∈ terms, Real.exp (logTerm bin - shift) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro bin _
  rw [← Real.exp_add, show shift + (logTerm bin - shift) = logTerm bin by ring]

theorem log_gain_eq_log_ratio {candidate reference : ℝ} (candidatePos : 0 < candidate)
    (referencePos : 0 < reference) :
    Real.log candidate - Real.log reference = Real.log (candidate / reference) :=
  (Real.log_div candidatePos.ne' referencePos.ne').symm

/-- Under the same observation measure, quoting the true positive density
maximizes expected log score when the expected log difference is integrable. -/
theorem expected_log_gain_against_truth_nonpositive {truth quote : ℝ → ℝ}
    (truthPositive : ∀ y, 0 < truth y) (quotePositive : ∀ y, 0 < quote y)
    (truthIntegrable : Integrable truth) (quoteIntegrable : Integrable quote)
    (truthUnit : ∫ y, truth y = 1) (quoteUnit : ∫ y, quote y = 1)
    (gainIntegrable : Integrable (fun y => truth y * (Real.log (quote y) - Real.log (truth y)))) :
    (∫ y, truth y * (Real.log (quote y) - Real.log (truth y))) ≤ 0 := by
  calc
    _ ≤ ∫ y, (quote y - truth y) := by
      apply integral_mono gainIntegrable (quoteIntegrable.sub truthIntegrable)
      intro y
      change truth y * (Real.log (quote y) - Real.log (truth y)) ≤ quote y - truth y
      rw [log_gain_eq_log_ratio (quotePositive y) (truthPositive y)]
      calc
        _ ≤ truth y * (quote y / truth y - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
            (div_pos (quotePositive y) (truthPositive y))) (truthPositive y).le
        _ = quote y - truth y := by
          have multiply : truth y * (quote y / truth y) = quote y := by
            field_simp [(truthPositive y).ne']
          rw [mul_sub, mul_one, multiply]
    _ = 0 := by rw [integral_sub quoteIntegrable truthIntegrable, quoteUnit, truthUnit, sub_self]

theorem paired_gain_bounds {candidate reference candidateLo candidateHi referenceLo referenceHi : ℝ}
    (candidateBounds : candidateLo ≤ candidate ∧ candidate ≤ candidateHi)
    (referenceBounds : referenceLo ≤ reference ∧ reference ≤ referenceHi) :
    candidateLo - referenceHi ≤ candidate - reference ∧
      candidate - reference ≤ candidateHi - referenceLo :=
  ⟨sub_le_sub candidateBounds.1 referenceBounds.2, sub_le_sub candidateBounds.2 referenceBounds.1⟩

end GeoLean.Statistics.GaussianScore
