import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One real wave mode with a nonnegative spatial eigenvalue. The recurrence
parameter is the eigenvalue times the squared time step. The endpoint energies
at parameters zero and four are semidefinite. -/

namespace GeoLean.Dynamics.CenteredWaveEnergy

noncomputable def advance (parameter previous current : ℝ) : ℝ :=
  (2 - parameter) * current - previous

noncomputable def energy (parameter previous current : ℝ) : ℝ :=
  previous ^ 2 + current ^ 2 - (2 - parameter) * previous * current

theorem energy_preserved (parameter previous current : ℝ) :
    energy parameter current (advance parameter previous current) = energy parameter previous current := by
  unfold advance energy
  ring

theorem energy_decomposition (parameter previous current : ℝ) :
    4 * energy parameter previous current =
      parameter * (previous + current) ^ 2 + (4 - parameter) * (previous - current) ^ 2 := by
  unfold energy
  ring

theorem energy_nonnegative (parameter previous current : ℝ)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 4) : 0 ≤ energy parameter previous current := by
  have left := mul_nonneg lower (sq_nonneg (previous + current))
  have right := mul_nonneg (sub_nonneg.mpr upper) (sq_nonneg (previous - current))
  linarith only [left, right, energy_decomposition parameter previous current]

theorem energy_coercive (parameter previous current : ℝ) :
    min parameter (4 - parameter) * (previous ^ 2 + current ^ 2) ≤
      2 * energy parameter previous current := by
  have left := mul_le_mul_of_nonneg_right (min_le_left parameter (4 - parameter))
    (sq_nonneg (previous + current))
  have right := mul_le_mul_of_nonneg_right (min_le_right parameter (4 - parameter))
    (sq_nonneg (previous - current))
  have sumOfSquares : min parameter (4 - parameter) *
      ((previous + current) ^ 2 + (previous - current) ^ 2) =
      2 * (min parameter (4 - parameter) * (previous ^ 2 + current ^ 2)) := by ring
  linarith only [left, right, sumOfSquares, energy_decomposition parameter previous current]

end GeoLean.Dynamics.CenteredWaveEnergy
