import Mathlib.Tactic

namespace GeoLean.Numerics.DamageTransfer

theorem spring_partition (k extension slip : ℚ) :
    k*((extension+slip)^2-extension^2)/2 =
      k*extension*slip + k*slip^2/2 := by ring

theorem nonnegative_excess (k slip : ℚ) (hk : 0 ≤ k) :
    0 ≤ k*slip^2/2 := by positivity

theorem energy_account (w stored residual fracture radiation : ℚ)
    (h : w-stored = residual+fracture+radiation) :
    w-stored-residual-fracture-radiation = 0 := by linarith

theorem same_strength (a b n p q : ℚ) (ha : a*(n-p) = b*(n-q)) (s : ℚ) :
    s*a*(n-p) = s*b*(n-q) := by
  linear_combination s*ha

theorem outside_support (v low high : ℚ) (h : high < v) :
    ¬ (low ≤ v ∧ v ≤ high) := by
  intro h'
  exact (not_le_of_gt h) h'.2

end GeoLean.Numerics.DamageTransfer
