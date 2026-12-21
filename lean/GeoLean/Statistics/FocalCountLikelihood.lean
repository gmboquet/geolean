import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional binomial masses, mixtures of two groups and bounds for
the difference of two logarithmic scores. The sampling law is an assumption. -/
namespace GeoLean.Statistics.FocalCountLikelihood

def smoothedRate (focal other : ℕ) : ℚ :=
  (focal + 1 : ℕ) / ((focal + other + 2 : ℕ) : ℚ)

def pointMass (focal other : ℕ) (p : ℚ) : ℚ :=
  ((focal + other).choose focal : ℚ) * p ^ focal * (1 - p) ^ other

def mixture (youngMass oldMass youngRate oldRate : ℚ) : ℚ :=
  youngMass * youngRate + oldMass * oldRate

theorem mixture_shift (w v young old : ℚ) :
    mixture w (1 - w) young old - mixture v (1 - v) young old =
      (w - v) * (young - old) := by
  unfold mixture
  ring

/-- A finite convex mixture of the conditional point masses supplies the
reported event probability if the stated within-band sampling law applies. -/
theorem score_bounds {candidate reference ratio : ℝ}
    (candidatePositive : 0 < candidate) (referencePositive : 0 < reference)
    (ratioExact : candidate / reference = ratio) :
    1 - ratio ≤ -Real.log candidate + Real.log reference ∧
      -Real.log candidate + Real.log reference ≤ ratio⁻¹ - 1 := by
  have ratioPositive : 0 < ratio := ratioExact ▸ div_pos candidatePositive referencePositive
  have score : -Real.log candidate + Real.log reference = -Real.log ratio := by
    rw [← ratioExact, Real.log_div candidatePositive.ne' referencePositive.ne']
    ring
  rw [score]
  exact ⟨by linarith [Real.log_le_sub_one_of_pos ratioPositive],
    by linarith [Real.one_sub_inv_le_log_of_pos ratioPositive]⟩

end GeoLean.Statistics.FocalCountLikelihood
