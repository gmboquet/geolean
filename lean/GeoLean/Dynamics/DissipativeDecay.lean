import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Rational spin-up and averaging factors for a positive exponential decay rate. -/
namespace GeoLean.Dynamics.DissipativeDecay

open MeasureTheory

theorem exponential_average (δ u v : ℝ) (positive : 0 < δ) (hu : 0 ≤ u) (uv : u < v) :
    (∫ t in u..v, Real.exp (-(δ*t)))/(v-u) ≤
      (1/(1+δ*u))*min 1 (1/(δ*(v-u))) := by
  let K := fun t : ℝ => Real.exp (-(δ*t))
  have width : 0 < v-u := sub_pos.mpr uv
  have cd : Continuous K := by dsimp only [K]; fun_prop
  have a : (∫ t in u..v, K t)/(v-u) ≤ K u := by
    apply (div_le_iff₀ width).mpr
    have bound := intervalIntegral.integral_mono_on (μ := volume) uv.le (cd.intervalIntegrable u v)
      (g := fun _ => K u) intervalIntegrable_const (fun t ht =>
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.1 positive.le)))
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm (v-u)] using bound
  have integral : (∫ t in u..v, K t) = (K u-K v)/δ := by
    have scale := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp) (a := u) (b := v) (-δ)
    rw [integral_exp] at scale
    apply (eq_div_iff positive.ne').mpr
    simp only [neg_mul] at scale
    change (∫ t in u..v, Real.exp (-(δ*t)))*δ = Real.exp (-(δ*u))-Real.exp (-(δ*v))
    linarith only [scale]
  have b : (∫ t in u..v, K t)/(v-u) ≤ K u*(1/(δ*(v-u))) := by
    rw [integral]
    calc
      _ ≤ (K u/δ)/(v-u) := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) positive.le) width.le
      _ = _ := by
        rw [div_div, div_eq_mul_one_div]
  have spin : K u ≤ 1/(1+δ*u) := by
    have denom : 0 < 1+δ*u := by linarith [mul_nonneg positive.le hu]
    have tangent : 1+δ*u ≤ Real.exp (δ*u) := by linarith only [Real.add_one_le_exp (δ*u)]
    simpa only [K,Real.exp_neg,one_div] using one_div_le_one_div_of_le denom tangent
  have lengthNonnegative : 0 ≤ 1/(δ*(v-u)) := (one_div_pos.mpr (mul_pos positive width)).le
  change (∫ t in u..v, K t)/(v-u) ≤ _
  by_cases short : 1 ≤ 1/(δ*(v-u))
  · rw [min_eq_left short,mul_one]
    exact a.trans spin
  · rw [min_eq_right (le_of_not_ge short)]
    exact b.trans (mul_le_mul_of_nonneg_right spin lengthNonnegative)

#print axioms exponential_average

end GeoLean.Dynamics.DissipativeDecay
