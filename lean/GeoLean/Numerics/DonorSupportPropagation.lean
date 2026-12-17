import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Algebraic donor and support facts for a flat, source-free Cartesian
finite-volume update with reflective walls. Mesh topology and accepted
native operands supply the hypotheses. -/
namespace GeoLean.Numerics.DonorSupportPropagation

noncomputable def debit (depth speed outwardVelocity : ℝ) : ℝ :=
  depth * (speed + outwardVelocity) / 2

theorem dry_debit (speed outwardVelocity : ℝ) : debit 0 speed outwardVelocity = 0 := by
  simp [debit]

/-- A rational gravity-wave upper bound is strictly positive at a wet donor.
Equality of the speed bound is allowed. -/
theorem wet_debit_positive {depth gravity wave speed outwardVelocity : ℝ}
    (h : 0 < depth) (g : 0 < gravity) (nonneg : 0 ≤ wave)
    (waveBound : gravity * depth ≤ wave ^ 2) (speedBound : |outwardVelocity| + wave ≤ speed) :
    0 < debit depth speed outwardVelocity := by
  have positive : 0 < wave := by
    by_contra hn
    have zero : wave = 0 := le_antisymm (le_of_not_gt hn) nonneg
    have impossible : gravity * depth ≤ 0 := by simpa [zero] using waveBound
    exact (not_le_of_gt (mul_pos g h)) impossible
  have factor : 0 < speed + outwardVelocity := by
    linarith only [speedBound, positive, neg_abs_le outwardVelocity]
  exact div_pos (mul_pos h factor) (by norm_num)

/-- The four outward velocity terms cancel in the hypothetical full debit.
Actual impermeable walls omit their debit and incoming amounts. -/
theorem retained_with_wall_debit
    (depth west east south north u v weightX weightY incoming omitted : ℝ) :
    depth - (weightX * (debit depth west (-u) + debit depth east u) +
      weightY * (debit depth south (-v) + debit depth north v)) + incoming + omitted =
    depth * (1 - (weightX * (west + east) + weightY * (south + north)) / 2) +
      incoming + omitted := by
  unfold debit
  ring

/-- At the ordinary CFL limit a strictly positive incoming transfer or
strictly positive omitted wall debit still gives positive closing depth. -/
theorem closing_positive_of_donor_or_wall
    {depth courant incoming omitted : ℝ} (h : 0 ≤ depth) (cfl : courant ≤ 1)
    (inward : 0 ≤ incoming) (wall : 0 ≤ omitted) (strict : 0 < incoming ∨ 0 < omitted) :
    0 < depth * (1 - courant) + incoming + omitted := by
  have retained := mul_nonneg h (sub_nonneg.mpr cfl)
  obtain hi | hw := strict
  · linarith only [retained, hi, wall]
  · linarith only [retained, inward, hw]

/-- Neighbor wetting, one-column locality and wall retention determine
the next rightmost index. Indices can count positive columns from zero. -/
theorem saturating_front_step {wall current next : ℕ} (within : current ≤ wall)
    (wet_neighbor : current < wall → current + 1 ≤ next)
    (one_column : next ≤ current + 1) (no_overflow : next ≤ wall)
    (wall_retains : current = wall → wall ≤ next) :
    next = min wall (current + 1) := by
  by_cases interior : current < wall
  · rw [Nat.min_eq_right (by omega : current + 1 ≤ wall)]
    exact le_antisymm one_column (wet_neighbor interior)
  · have atWall : current = wall := by omega
    rw [atWall, Nat.min_eq_left (by omega : wall ≤ wall + 1)]
    exact le_antisymm no_overflow (wall_retains atWall)

theorem saturating_front_after_steps (wall : ℕ) (front : ℕ → ℕ)
    (initial : front 0 ≤ wall)
    (advance : ∀ k, front (k + 1) = min wall (front k + 1)) (steps : ℕ) :
    front steps = min wall (front 0 + steps) := by
  induction steps with
  | zero => simpa using (Nat.min_eq_right initial).symm
  | succ k ih =>
    rw [show Nat.succ k = k + 1 by omega, advance, ih]
    by_cases h : front 0 + k ≤ wall
    · simp only [Nat.min_eq_right h, Nat.add_assoc]
    · have before : wall ≤ front 0 + k := by omega
      have after : wall ≤ front 0 + (k + 1) := by omega
      rw [Nat.min_eq_left before, Nat.min_eq_left (by omega : wall ≤ wall + 1), Nat.min_eq_left after]

end GeoLean.Numerics.DonorSupportPropagation
