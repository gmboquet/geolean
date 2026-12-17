import Mathlib.Tactic

namespace GeoLean.Numerics.WeatherScales

def energy (x : ℚ) := x^2 / 2

theorem transfer (x y c s : ℚ) (h : c^2+s^2=1) :
    energy (c*x+s*y) + energy (c*y-s*x) = energy x + energy y := by
  unfold energy
  linear_combination (x^2/2+y^2/2)*h

theorem split (x y : ℚ) :
    (energy (x+y) + energy (x-y))/2 = energy x + energy y := by
  unfold energy
  ring

theorem damping (x d : ℚ) (lo : 0 ≤ d) (hi : d ≤ 1) :
    0 ≤ energy x - energy (d*x) := by
  unfold energy
  have h : 0 ≤ (1-d)*(1+d)*x^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg x)
  linarith

theorem growth (x y c s g : ℚ) (h : c^2+s^2=1) :
    energy (g*(c*x+s*y)) + energy (g*(c*y-s*x)) =
      g^2*(energy x+energy y) := by
  have w := transfer x y c s h
  rw [← w]
  unfold energy
  ring

/-- If propagation has no smoothing or forcing, the factor-two
amplitude growth gives a one-day shift for a halved initialization. -/
def exact_energy (a : ℚ) (n : ℕ) := energy a * 4^n

theorem shift (a : ℚ) (n : ℕ) :
    exact_energy (a/2) (n+1) = exact_energy a n := by
  unfold exact_energy energy
  rw [pow_succ]
  ring

theorem example_crossings :
    exact_energy (1/4) 2 < 2 ∧ exact_energy (1/4) 3 = 2 ∧
    exact_energy (1/8) 3 < 2 ∧ exact_energy (1/8) 4 = 2 := by
  norm_num [exact_energy,energy]

/-- Projecting away the second mode after every day leaves only
the factor 6/5 on the first component from day two onward. -/
theorem smoothed_example :
    energy ((2/5)*(6/5)^4) < 2 ∧ energy ((1/5)*(6/5)^4) < 2 := by
  norm_num [energy]

theorem cancellation (u v t : ℚ) :
    ((u+t)+(v-t))/2 = (u+v)/2 := by ring

theorem mean_error_blind (t : ℚ) :
    energy ((t + -t)/2) = 0 ∧ energy ((t - -t)/2) = energy t := by
  unfold energy
  constructor <;> ring

/-- Bounds for the two-point scalar score when truth lies between
the members. A sharper forecast may fail once the outcome moves. -/
theorem between (a b y : ℚ) (h : a ≤ y) (k : y ≤ b) :
    (|a-y|+|b-y|)/2 - |a-b|/4 = (b-a)/4 := by
  rw [abs_of_nonpos (show a-y ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ b-y by linarith),
      abs_of_nonpos (show a-b ≤ 0 by linarith)]
  ring

end GeoLean.Numerics.WeatherScales
