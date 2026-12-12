import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-!
# Rigorous perturbation bounds for finite numerical sums

These elementary bridges bound accumulated approximation error without
assuming a particular floating-point format.  The local errors may come from
rounding, quadrature, solver termination, or observations; establishing each
local bound remains the caller's responsibility.
-/

namespace GeoLean.Numerics.FiniteSumError

open scoped BigOperators

/-- Approximating each summand over a finite index set bounds the norm of the
sum error by the sum of the local error bounds. -/
theorem norm_sum_sub_le {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f g : ι → E) (ε : ι → ℝ)
    (localBound : ∀ i ∈ s, ‖f i - g i‖ ≤ ε i) :
    ‖(∑ i ∈ s, f i) - (∑ i ∈ s, g i)‖ ≤ ∑ i ∈ s, ε i := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum localBound)

/-- Real-valued finite sums accumulate absolute approximation errors
additively. -/
theorem abs_sum_sub_le {ι : Type*} (s : Finset ι) (f g ε : ι → ℝ)
    (localBound : ∀ i ∈ s, |f i - g i| ≤ ε i) :
    |(∑ i ∈ s, f i) - (∑ i ∈ s, g i)| ≤ ∑ i ∈ s, ε i := by
  simpa only [Real.norm_eq_abs] using norm_sum_sub_le s f g ε localBound

/-- A product perturbation bound using exact-operand envelopes.  The final
cross term retains the interaction of the two local errors rather than
silently linearizing it away. -/
theorem abs_mul_sub_mul_le (a b x y α β X Y : ℝ)
    (ha : |a - x| ≤ α) (hb : |b - y| ≤ β)
    (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |a * b - x * y| ≤ α * Y + X * β + α * β := by
  have hα : 0 ≤ α := (abs_nonneg (a - x)).trans ha
  have hX : 0 ≤ X := (abs_nonneg x).trans hx
  calc
    |a * b - x * y| =
        |(a - x) * y + x * (b - y) + (a - x) * (b - y)| := by
      congr 1
      ring
    _ ≤ |(a - x) * y| + |x * (b - y)| + |(a - x) * (b - y)| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |a - x| * |y| + |x| * |b - y| + |a - x| * |b - y| := by
      simp only [abs_mul]
    _ ≤ α * Y + X * β + α * β := by
      exact add_le_add
        (add_le_add (mul_le_mul ha hy (abs_nonneg _) hα)
          (mul_le_mul hx hb (abs_nonneg _) hX))
        (mul_le_mul ha hb (abs_nonneg _) hα)

/-- The scalar product over a finite index set has a rigorous accumulated
error bound, including every product's cross-error term. -/
theorem abs_sum_mul_sub_le {ι : Type*} (s : Finset ι)
    (a b x y α β X Y : ι → ℝ)
    (ha : ∀ i ∈ s, |a i - x i| ≤ α i)
    (hb : ∀ i ∈ s, |b i - y i| ≤ β i)
    (hx : ∀ i ∈ s, |x i| ≤ X i)
    (hy : ∀ i ∈ s, |y i| ≤ Y i) :
    |(∑ i ∈ s, a i * b i) - (∑ i ∈ s, x i * y i)| ≤
      ∑ i ∈ s, (α i * Y i + X i * β i + α i * β i) := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ s, (a i * b i - x i * y i)| ≤
        ∑ i ∈ s, |a i * b i - x i * y i| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le s (fun i => a i * b i - x i * y i))
    _ ≤ ∑ i ∈ s, (α i * Y i + X i * β i + α i * β i) := by
      exact Finset.sum_le_sum fun i hi => abs_mul_sub_mul_le
        (a i) (b i) (x i) (y i) (α i) (β i) (X i) (Y i)
        (ha i hi) (hb i hi) (hx i hi) (hy i hi)

#print axioms norm_sum_sub_le
#print axioms abs_sum_sub_le
#print axioms abs_mul_sub_mul_le
#print axioms abs_sum_mul_sub_le

end GeoLean.Numerics.FiniteSumError
