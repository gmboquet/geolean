import Mathlib.Tactic

/-! Compose verified local defects in a common norm. The proof does not
assign values or scientific authority to a caller's numerical inputs. -/

namespace GeoLean.Numerics.ForecastError

def accumulatedBound (gain defect : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => gain n * accumulatedBound gain defect initial n + defect n

theorem accumulated_bound (error gain defect : ℕ → ℝ) (initial : ℝ)
    (initialBound : error 0 ≤ initial) (gainNonnegative : ∀ n, 0 ≤ gain n)
    (localBound : ∀ n, error (n + 1) ≤ gain n * error n + defect n) (n : ℕ) :
    error n ≤ accumulatedBound gain defect initial n := by
  induction n with
  | zero => exact initialBound
  | succ k ih =>
    exact (localBound k).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left ih (gainNonnegative k)) _)

theorem weighted_observation_bound {ι : Type*} [Fintype ι]
    (weight trueState computedState radius : ι → ℝ) (gain supportError observationError : ℝ)
    (gainNonnegative : 0 ≤ gain)
    (bounds : ∀ i, |trueState i - computedState i| ≤ radius i)
    (observation : observationError ≤
      gain * ∑ i, |weight i| * |trueState i - computedState i| + supportError) :
    observationError ≤ gain * ∑ i, |weight i| * radius i + supportError := by
  apply observation.trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ gainNonnegative
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bounds i) (abs_nonneg _))

#print axioms accumulated_bound
#print axioms weighted_observation_bound

end GeoLean.Numerics.ForecastError
