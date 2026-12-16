import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Necessary tests of monotone secants under bounded errors on four samples.
No differentiability, distribution or independence is assumed. The bounds
on the measurement operator and elapsed times are external premises. -/
namespace GeoLean.Numerics.SecantReversal

theorem difference {a b x y r c : ℝ} (ha : |x - (a+c)| ≤ r) (hb : |y - (b+c)| ≤ r) :
    b - a - 2*r ≤ y-x ∧ y-x ≤ b - a + 2*r := by
  rw [abs_le] at ha hb
  constructor <;> linarith

theorem upper {u dt uMax dtMin : ℝ} (lo : 0 < dtMin) (clock : dtMin ≤ dt)
    (rise : u ≤ uMax) (nonneg : 0 ≤ uMax) :
    u/dt ≤ uMax/dtMin := by
  have h : 0 < dt := lt_of_lt_of_le lo clock
  apply (div_le_div_iff₀ h lo).mpr
  exact le_trans (mul_le_mul_of_nonneg_right rise lo.le)
    (mul_le_mul_of_nonneg_left clock nonneg)

theorem lower {u dt uMin dtMax : ℝ} (lo : 0 < dt) (clock : dt ≤ dtMax)
    (rise : uMin ≤ u) (nonneg : 0 ≤ uMin) :
    uMin/dtMax ≤ u/dt := by
  have h : 0 < dtMax := lt_of_lt_of_le lo clock
  apply (div_le_div_iff₀ h lo).mpr
  exact le_trans (mul_le_mul_of_nonneg_left clock nonneg)
    (mul_le_mul_of_nonneg_right rise h.le)

/-- Necessary common endpoint radius for a faster segment to be
no steeper than an adjacent, nominally slower segment. -/
theorem radiusFloor {slow fast short long r a b : ℝ}
    (hs : 0 < short) (hf : 0 < long)
    (lhs : (fast-2*r)/long ≤ b) (rhs : a ≤ (slow+2*r)/short)
    (ordered : b ≤ a) :
    (short*fast - long*slow) / (2*(short + long)) ≤ r := by
  have h := (div_le_div_iff₀ hf hs).mp (le_trans lhs (le_trans ordered rhs))
  apply (div_le_iff₀ (by positivity : 0 < 2*(short + long))).mpr
  nlinarith

theorem reversal {a b c hi mid last : ℝ} (left : a ≤ hi)
    (middle : mid ≤ b) (right : c ≤ last) (firstGap : hi < mid) (lastGap : last < mid) :
    a < b ∧ c < b ∧ ¬ (a ≤ b ∧ b ≤ c) ∧ ¬ (c ≤ b ∧ b ≤ a) := by
  have ab := lt_of_le_of_lt left (lt_of_lt_of_le firstGap middle)
  have cb := lt_of_le_of_lt right (lt_of_lt_of_le lastGap middle)
  exact ⟨ab, cb, fun h => (not_le_of_gt cb) h.2, fun h => (not_le_of_gt ab) h.2⟩

/-- A quadratic, including an affine response, has ordered secants
on any strictly increasing four times. -/
noncomputable def quadratic (u v w t : ℝ) := u + v*t + w*t^2

theorem slope (u v w x y : ℝ) (h : x < y) :
    (quadratic u v w y - quadratic u v w x)/(y-x) = v + w*(x+y) := by
  unfold quadratic
  apply (div_eq_iff (sub_pos.mpr h).ne').mpr
  ring

theorem quadraticImpossible (u v w x y z t : ℝ) (xy : x < y) (yz : y < z) (zt : z < t)
    (left : (quadratic u v w y - quadratic u v w x)/(y-x) <
      (quadratic u v w z - quadratic u v w y)/(z-y))
    (right : (quadratic u v w t - quadratic u v w z)/(t-z) <
      (quadratic u v w z - quadratic u v w y)/(z-y)) : False := by
  rw [slope u v w x y xy, slope u v w y z yz] at left
  rw [slope u v w z t zt, slope u v w y z yz] at right
  rcases le_total 0 w with h | h
  · nlinarith [mul_nonneg h (sub_pos.mpr (lt_trans yz zt)).le]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sub_pos.mpr (lt_trans xy yz)).le]

end GeoLean.Numerics.SecantReversal
