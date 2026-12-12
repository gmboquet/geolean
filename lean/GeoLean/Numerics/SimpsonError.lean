import GeoLean.Numerics.SimpsonPolynomialError
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# General fourth-derivative error for Simpson quadrature

The oriented one-panel Simpson approximation is
`(b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)`. For a function with
four explicit derivatives on the unordered closed interval, and with the first
through fourth derivatives interval-integrable, its signed error has an exact
Peano-kernel representation. The kernels on the two half-panels are

* `(x - a)^3 * (2 * (b - a) - 3 * (x - a)) / 72`, and
* `(b - x)^3 * (2 * (b - a) - 3 * (b - x)) / 72`.

Each kernel has oriented integral `(b - a)^5 / 5760` over its half-panel.
Consequently, on an ordered interval with `|f'''' x| ≤ M`, the absolute
Simpson-minus-integral error is at most `M * (b - a)^5 / 2880`.

The proof splits at the midpoint and integrates by parts four times on each
half-panel. No continuity or boundedness of the fourth derivative is assumed
beyond the explicit pointwise derivative, integrability, and bound hypotheses.
-/

namespace GeoLean.Numerics.SimpsonError

open MeasureTheory Set
open scoped Interval
open SimpsonPolynomialError

/-- The Peano kernel on the oriented half-panel from `a` to `(a + b) / 2`. -/
noncomputable def simpsonLeftKernel (a b x : ℝ) : ℝ :=
  (x - a) ^ 3 * (2 * (b - a) - 3 * (x - a)) / 72

/-- The Peano kernel on the oriented half-panel from `(a + b) / 2` to `b`. -/
noncomputable def simpsonRightKernel (a b x : ℝ) : ℝ :=
  (b - x) ^ 3 * (2 * (b - a) - 3 * (b - x)) / 72

private noncomputable def leftDeriv₁ (a b x : ℝ) : ℝ :=
  (x - a) ^ 2 * (a + b - 2 * x) / 12

private noncomputable def leftDeriv₂ (a b x : ℝ) : ℝ :=
  (x - a) * (2 * a + b - 3 * x) / 6

private noncomputable def leftDeriv₃ (a b x : ℝ) : ℝ :=
  (5 * a + b - 6 * x) / 6

private noncomputable def rightDeriv₁ (a b x : ℝ) : ℝ :=
  (b - x) ^ 2 * (a + b - 2 * x) / 12

private noncomputable def rightDeriv₂ (a b x : ℝ) : ℝ :=
  (b - x) * (3 * x - a - 2 * b) / 6

private noncomputable def rightDeriv₃ (a b x : ℝ) : ℝ :=
  (a + 5 * b - 6 * x) / 6

private theorem hasDerivAt_leftKernel (a b x : ℝ) :
    HasDerivAt (simpsonLeftKernel a b) (leftDeriv₁ a b x) x := by
  unfold simpsonLeftKernel leftDeriv₁
  convert ((((hasDerivAt_id x).sub_const a).pow 3).mul
    (((hasDerivAt_const x (2 * (b - a))).sub
      (((hasDerivAt_const x (3 : ℝ)).mul ((hasDerivAt_id x).sub_const a)))))).div_const 72 using 1
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

private theorem hasDerivAt_leftDeriv₁ (a b x : ℝ) :
    HasDerivAt (leftDeriv₁ a b) (leftDeriv₂ a b x) x := by
  unfold leftDeriv₁ leftDeriv₂
  convert ((((hasDerivAt_id x).sub_const a).pow 2).mul
    (((hasDerivAt_const x (a + b)).sub
      ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x))))).div_const 12 using 1
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

private theorem hasDerivAt_leftDeriv₂ (a b x : ℝ) :
    HasDerivAt (leftDeriv₂ a b) (leftDeriv₃ a b x) x := by
  unfold leftDeriv₂ leftDeriv₃
  convert (((hasDerivAt_id x).sub_const a).mul
    (((hasDerivAt_const x (2 * a + b)).sub
      ((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id x))))).div_const 6 using 1
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
  ring

private theorem hasDerivAt_leftDeriv₃ (a b x : ℝ) :
    HasDerivAt (leftDeriv₃ a b) (-1) x := by
  unfold leftDeriv₃
  convert (((hasDerivAt_const x (5 * a + b)).sub
    ((hasDerivAt_const x (6 : ℝ)).mul (hasDerivAt_id x)))).div_const 6 using 1
  norm_num

private theorem hasDerivAt_rightKernel (a b x : ℝ) :
    HasDerivAt (simpsonRightKernel a b) (rightDeriv₁ a b x) x := by
  unfold simpsonRightKernel rightDeriv₁
  convert ((((hasDerivAt_const x b).sub (hasDerivAt_id x)).pow 3).mul
    (((hasDerivAt_const x (2 * (b - a))).sub
      (((hasDerivAt_const x (3 : ℝ)).mul
        ((hasDerivAt_const x b).sub (hasDerivAt_id x))))))).div_const 72 using 1
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

private theorem hasDerivAt_rightDeriv₁ (a b x : ℝ) :
    HasDerivAt (rightDeriv₁ a b) (rightDeriv₂ a b x) x := by
  unfold rightDeriv₁ rightDeriv₂
  convert ((((hasDerivAt_const x b).sub (hasDerivAt_id x)).pow 2).mul
    (((hasDerivAt_const x (a + b)).sub
      ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x))))).div_const 12 using 1
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

private theorem hasDerivAt_rightDeriv₂ (a b x : ℝ) :
    HasDerivAt (rightDeriv₂ a b) (rightDeriv₃ a b x) x := by
  unfold rightDeriv₂ rightDeriv₃
  convert (((hasDerivAt_const x b).sub (hasDerivAt_id x)).mul
    (((hasDerivAt_const x (3 : ℝ)).mul (hasDerivAt_id x)).sub_const
      (a + 2 * b))).div_const 6 using 1
  · funext y
    simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
    ring
  · simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
    ring

private theorem hasDerivAt_rightDeriv₃ (a b x : ℝ) :
    HasDerivAt (rightDeriv₃ a b) (-1) x := by
  unfold rightDeriv₃
  convert (((hasDerivAt_const x (a + 5 * b)).sub
    ((hasDerivAt_const x (6 : ℝ)).mul (hasDerivAt_id x)))).div_const 6 using 1
  norm_num

private theorem leftDeriv₁_intervalIntegrable (a b c d : ℝ) :
    IntervalIntegrable (leftDeriv₁ a b) volume c d := by
  apply Continuous.intervalIntegrable
  unfold leftDeriv₁
  fun_prop

private theorem leftDeriv₂_intervalIntegrable (a b c d : ℝ) :
    IntervalIntegrable (leftDeriv₂ a b) volume c d := by
  apply Continuous.intervalIntegrable
  unfold leftDeriv₂
  fun_prop

private theorem leftDeriv₃_intervalIntegrable (a b c d : ℝ) :
    IntervalIntegrable (leftDeriv₃ a b) volume c d := by
  apply Continuous.intervalIntegrable
  unfold leftDeriv₃
  fun_prop

private theorem rightDeriv₁_intervalIntegrable (a b c d : ℝ) :
    IntervalIntegrable (rightDeriv₁ a b) volume c d := by
  apply Continuous.intervalIntegrable
  unfold rightDeriv₁
  fun_prop

private theorem rightDeriv₂_intervalIntegrable (a b c d : ℝ) :
    IntervalIntegrable (rightDeriv₂ a b) volume c d := by
  apply Continuous.intervalIntegrable
  unfold rightDeriv₂
  fun_prop

private theorem rightDeriv₃_intervalIntegrable (a b c d : ℝ) :
    IntervalIntegrable (rightDeriv₃ a b) volume c d := by
  apply Continuous.intervalIntegrable
  unfold rightDeriv₃
  fun_prop

/-- Exact oriented integral of the left Simpson Peano kernel. -/
theorem integral_simpsonLeftKernel (a b : ℝ) :
    (∫ x in a..(a + b) / 2, simpsonLeftKernel a b x) = (b - a) ^ 5 / 5760 := by
  let F : ℝ → ℝ := fun x => (b - a) * (x - a) ^ 4 / 144 - (x - a) ^ 5 / 120
  have hF (x : ℝ) : HasDerivAt F (simpsonLeftKernel a b x) x := by
    unfold F simpsonLeftKernel
    convert (((((hasDerivAt_const x (b - a)).mul (((hasDerivAt_id x).sub_const a).pow 4))).div_const 144).sub
      ((((hasDerivAt_id x).sub_const a).pow 5).div_const 120)) using 1
    simp only [id_eq, Pi.pow_apply]
    ring
  have hcont : Continuous (simpsonLeftKernel a b) := by
    unfold simpsonLeftKernel
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) (hcont.intervalIntegrable a ((a + b) / 2))]
  dsimp only [F]
  ring

/-- Exact oriented integral of the right Simpson Peano kernel. -/
theorem integral_simpsonRightKernel (a b : ℝ) :
    (∫ x in (a + b) / 2..b, simpsonRightKernel a b x) = (b - a) ^ 5 / 5760 := by
  let F : ℝ → ℝ := fun x => -(b - a) * (b - x) ^ 4 / 144 + (b - x) ^ 5 / 120
  have hF (x : ℝ) : HasDerivAt F (simpsonRightKernel a b x) x := by
    unfold F simpsonRightKernel
    convert (((((hasDerivAt_const x (-(b - a))).mul
      (((hasDerivAt_const x b).sub (hasDerivAt_id x)).pow 4))).div_const 144).add
      ((((hasDerivAt_const x b).sub (hasDerivAt_id x)).pow 5).div_const 120)) using 1
    simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
    ring
  have hcont : Continuous (simpsonRightKernel a b) := by
    unfold simpsonRightKernel
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) (hcont.intervalIntegrable ((a + b) / 2) b)]
  dsimp only [F]
  ring

/-- Exact remainder on the left half-panel. The midpoint first-derivative term
is cancelled by the corresponding right half-panel identity. -/
private theorem left_half_identity
    (f f' f'' f''' f'''' : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ x ∈ [[a, (a + b) / 2]], HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ [[a, (a + b) / 2]], HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ [[a, (a + b) / 2]], HasDerivAt f'' (f''' x) x)
    (hf''' : ∀ x ∈ [[a, (a + b) / 2]], HasDerivAt f''' (f'''' x) x)
    (hf'_int : IntervalIntegrable f' volume a ((a + b) / 2))
    (hf''_int : IntervalIntegrable f'' volume a ((a + b) / 2))
    (hf'''_int : IntervalIntegrable f''' volume a ((a + b) / 2))
    (hf''''_int : IntervalIntegrable f'''' volume a ((a + b) / 2)) :
    (∫ x in a..(a + b) / 2, simpsonLeftKernel a b x * f'''' x) =
      (b - a) ^ 4 / 1152 * f''' ((a + b) / 2) +
        (b - a) / 6 * f a + (b - a) / 3 * f ((a + b) / 2) -
        (b - a) ^ 2 / 24 * f' ((a + b) / 2) - ∫ x in a..(a + b) / 2, f x := by
  let m := (a + b) / 2
  have hparts₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_leftKernel a b x) hf'''
    (leftDeriv₁_intervalIntegrable a b _ _) hf''''_int
  have hparts₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_leftDeriv₁ a b x) hf''
    (leftDeriv₂_intervalIntegrable a b _ _) hf'''_int
  have hparts₃ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_leftDeriv₂ a b x) hf'
    (leftDeriv₃_intervalIntegrable a b _ _) hf''_int
  have hparts₄ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_leftDeriv₃ a b x) hf
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume a m)
    hf'_int
  simp only [show (a + b) / 2 = m from rfl] at hparts₁ hparts₂ hparts₃ hparts₄
  have hk_a : simpsonLeftKernel a b a = 0 := by simp [simpsonLeftKernel]
  have hk_m : simpsonLeftKernel a b m = (b - a) ^ 4 / 1152 := by
    unfold simpsonLeftKernel
    dsimp only [m]
    ring
  have hk1_a : leftDeriv₁ a b a = 0 := by simp [leftDeriv₁]
  have hk1_m : leftDeriv₁ a b m = 0 := by
    unfold leftDeriv₁
    dsimp only [m]
    ring
  have hk2_a : leftDeriv₂ a b a = 0 := by simp [leftDeriv₂]
  have hk2_m : leftDeriv₂ a b m = -(b - a) ^ 2 / 24 := by
    simp only [leftDeriv₂, m]
    ring
  have hk3_a : leftDeriv₃ a b a = (b - a) / 6 := by simp [leftDeriv₃]; ring
  have hk3_m : leftDeriv₃ a b m = -(b - a) / 3 := by simp [leftDeriv₃, m]; ring
  simp only [hk_a, hk_m, zero_mul, sub_zero] at hparts₁
  simp only [hk1_a, hk1_m, zero_mul, sub_zero] at hparts₂
  simp only [hk2_a, hk2_m, zero_mul, sub_zero] at hparts₃
  simp only [hk3_a, hk3_m] at hparts₄
  simp only [neg_mul, one_mul, intervalIntegral.integral_neg] at hparts₄
  rw [hparts₁, hparts₂, hparts₃, hparts₄]
  ring

/-- Exact remainder on the right half-panel. -/
private theorem right_half_identity
    (f f' f'' f''' f'''' : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ x ∈ [[(a + b) / 2, b]], HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ [[(a + b) / 2, b]], HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ [[(a + b) / 2, b]], HasDerivAt f'' (f''' x) x)
    (hf''' : ∀ x ∈ [[(a + b) / 2, b]], HasDerivAt f''' (f'''' x) x)
    (hf'_int : IntervalIntegrable f' volume ((a + b) / 2) b)
    (hf''_int : IntervalIntegrable f'' volume ((a + b) / 2) b)
    (hf'''_int : IntervalIntegrable f''' volume ((a + b) / 2) b)
    (hf''''_int : IntervalIntegrable f'''' volume ((a + b) / 2) b) :
    (∫ x in (a + b) / 2..b, simpsonRightKernel a b x * f'''' x) =
      -(b - a) ^ 4 / 1152 * f''' ((a + b) / 2) +
        (b - a) / 3 * f ((a + b) / 2) + (b - a) / 6 * f b +
        (b - a) ^ 2 / 24 * f' ((a + b) / 2) - ∫ x in (a + b) / 2..b, f x := by
  let m := (a + b) / 2
  have hparts₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_rightKernel a b x) hf'''
    (rightDeriv₁_intervalIntegrable a b _ _) hf''''_int
  have hparts₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_rightDeriv₁ a b x) hf''
    (rightDeriv₂_intervalIntegrable a b _ _) hf'''_int
  have hparts₃ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_rightDeriv₂ a b x) hf'
    (rightDeriv₃_intervalIntegrable a b _ _) hf''_int
  have hparts₄ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_rightDeriv₃ a b x) hf
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume m b)
    hf'_int
  simp only [show (a + b) / 2 = m from rfl] at hparts₁ hparts₂ hparts₃ hparts₄
  have hk_b : simpsonRightKernel a b b = 0 := by simp [simpsonRightKernel]
  have hk_m : simpsonRightKernel a b m = (b - a) ^ 4 / 1152 := by
    unfold simpsonRightKernel
    dsimp only [m]
    ring
  have hk1_b : rightDeriv₁ a b b = 0 := by simp [rightDeriv₁]
  have hk1_m : rightDeriv₁ a b m = 0 := by
    unfold rightDeriv₁
    dsimp only [m]
    ring
  have hk2_b : rightDeriv₂ a b b = 0 := by simp [rightDeriv₂]
  have hk2_m : rightDeriv₂ a b m = -(b - a) ^ 2 / 24 := by
    simp only [rightDeriv₂, m]
    ring
  have hk3_b : rightDeriv₃ a b b = -(b - a) / 6 := by simp [rightDeriv₃]; ring
  have hk3_m : rightDeriv₃ a b m = (b - a) / 3 := by simp [rightDeriv₃, m]; ring
  simp only [hk_b, hk_m, zero_mul] at hparts₁
  simp only [hk1_b, hk1_m, zero_mul, sub_zero] at hparts₂
  simp only [hk2_b, hk2_m, zero_mul] at hparts₃
  simp only [hk3_b, hk3_m] at hparts₄
  simp only [neg_mul, one_mul, intervalIntegral.integral_neg] at hparts₄
  rw [hparts₁, hparts₂, hparts₃, hparts₄]
  ring

/-- **Exact general Simpson remainder.** The signed Simpson-minus-integral
error is the sum of the fourth derivative against the explicit Peano kernels
on the two oriented half-panels. No ordering of the endpoints is required. -/
theorem simpson_sub_integral_eq_integral_kernels_mul
    (f f' f'' f''' f'''' : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ [[a, b]], HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ [[a, b]], HasDerivAt f'' (f''' x) x)
    (hf''' : ∀ x ∈ [[a, b]], HasDerivAt f''' (f'''' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf'''_int : IntervalIntegrable f''' volume a b)
    (hf''''_int : IntervalIntegrable f'''' volume a b) :
    simpson f a b - (∫ x in a..b, f x) =
      (∫ x in a..(a + b) / 2, simpsonLeftKernel a b x * f'''' x) +
        ∫ x in (a + b) / 2..b, simpsonRightKernel a b x * f'''' x := by
  let m := (a + b) / 2
  have hm : m ∈ [[a, b]] := by
    rw [mem_uIcc]
    rcases le_total a b with hab | hba
    · exact Or.inl ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    · exact Or.inr ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hsub_left : [[a, m]] ⊆ [[a, b]] :=
    Set.uIcc_subset_uIcc left_mem_uIcc hm
  have hsub_right : [[m, b]] ⊆ [[a, b]] :=
    Set.uIcc_subset_uIcc hm right_mem_uIcc
  have hf_int_left : IntervalIntegrable f volume a m :=
    (HasDerivAt.continuousOn (fun x hx => hf x (hsub_left hx))).intervalIntegrable
  have hf_int_right : IntervalIntegrable f volume m b :=
    (HasDerivAt.continuousOn (fun x hx => hf x (hsub_right hx))).intervalIntegrable
  have hleft := left_half_identity f f' f'' f''' f'''' a b
    (fun x hx => hf x (hsub_left hx)) (fun x hx => hf' x (hsub_left hx))
    (fun x hx => hf'' x (hsub_left hx)) (fun x hx => hf''' x (hsub_left hx))
    (hf'_int.mono_set hsub_left) (hf''_int.mono_set hsub_left)
    (hf'''_int.mono_set hsub_left) (hf''''_int.mono_set hsub_left)
  have hright := right_half_identity f f' f'' f''' f'''' a b
    (fun x hx => hf x (hsub_right hx)) (fun x hx => hf' x (hsub_right hx))
    (fun x hx => hf'' x (hsub_right hx)) (fun x hx => hf''' x (hsub_right hx))
    (hf'_int.mono_set hsub_right) (hf''_int.mono_set hsub_right)
    (hf'''_int.mono_set hsub_right) (hf''''_int.mono_set hsub_right)
  rw [hleft, hright, ← intervalIntegral.integral_add_adjacent_intervals hf_int_left hf_int_right]
  unfold simpson
  dsimp only [m]
  ring

/-- **Standard fourth-derivative Simpson error bound.** On an ordered interval,
if `|f'''' x| ≤ M` throughout `Icc a b`, then the absolute signed error is at
most `M * (b - a)^5 / 2880`. -/
theorem abs_simpson_sub_integral_le
    (f f' f'' f''' f'''' : ℝ → ℝ) (a b M : ℝ) (hab : a ≤ b)
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ [[a, b]], HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ [[a, b]], HasDerivAt f'' (f''' x) x)
    (hf''' : ∀ x ∈ [[a, b]], HasDerivAt f''' (f'''' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf'''_int : IntervalIntegrable f''' volume a b)
    (hf''''_int : IntervalIntegrable f'''' volume a b)
    (hf''''_bound : ∀ x ∈ Icc a b, |f'''' x| ≤ M) :
    |simpson f a b - (∫ x in a..b, f x)| ≤ M * (b - a) ^ 5 / 2880 := by
  let m := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hleft_nonneg (x : ℝ) (hx : x ∈ Icc a m) : 0 ≤ simpsonLeftKernel a b x := by
    unfold simpsonLeftKernel
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hfactor : 0 ≤ 2 * (b - a) - 3 * (x - a) := by
      have hxm : x ≤ m := hx.2
      dsimp [m] at hxm
      linarith
    positivity
  have hright_nonneg (x : ℝ) (hx : x ∈ Icc m b) : 0 ≤ simpsonRightKernel a b x := by
    unfold simpsonRightKernel
    have hxb : 0 ≤ b - x := sub_nonneg.mpr hx.2
    have hfactor : 0 ≤ 2 * (b - a) - 3 * (b - x) := by
      have hxm : m ≤ x := hx.1
      dsimp [m] at hxm
      linarith
    positivity
  have hleft_pointwise (x : ℝ) (hx : x ∈ Ioc a m) :
      ‖simpsonLeftKernel a b x * f'''' x‖ ≤ M * simpsonLeftKernel a b x := by
    have hk := hleft_nonneg x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    have hxab : x ∈ Icc a b := ⟨hx.1.le, hx.2.trans hmb⟩
    nlinarith [hf''''_bound x hxab]
  have hright_pointwise (x : ℝ) (hx : x ∈ Ioc m b) :
      ‖simpsonRightKernel a b x * f'''' x‖ ≤ M * simpsonRightKernel a b x := by
    have hk := hright_nonneg x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    have hxab : x ∈ Icc a b := ⟨ham.trans hx.1.le, hx.2⟩
    nlinarith [hf''''_bound x hxab]
  have hleft_majorant : IntervalIntegrable
      (fun x => M * simpsonLeftKernel a b x) volume a m := by
    apply Continuous.intervalIntegrable
    unfold simpsonLeftKernel
    fun_prop
  have hright_majorant : IntervalIntegrable
      (fun x => M * simpsonRightKernel a b x) volume m b := by
    apply Continuous.intervalIntegrable
    unfold simpsonRightKernel
    fun_prop
  rw [simpson_sub_integral_eq_integral_kernels_mul f f' f'' f''' f'''' a b
    hf hf' hf'' hf''' hf'_int hf''_int hf'''_int hf''''_int]
  calc
    |(∫ x in a..m, simpsonLeftKernel a b x * f'''' x) +
        ∫ x in m..b, simpsonRightKernel a b x * f'''' x|
      ≤ |∫ x in a..m, simpsonLeftKernel a b x * f'''' x| +
        |∫ x in m..b, simpsonRightKernel a b x * f'''' x| := abs_add_le _ _
    _ ≤ (∫ x in a..m, M * simpsonLeftKernel a b x) +
        ∫ x in m..b, M * simpsonRightKernel a b x := by
      apply add_le_add
      · simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le ham
            (Filter.Eventually.of_forall hleft_pointwise) hleft_majorant
      · simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_of_norm_le hmb
            (Filter.Eventually.of_forall hright_pointwise) hright_majorant
    _ = M * (b - a) ^ 5 / 2880 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_simpsonLeftKernel, integral_simpsonRightKernel]
      ring

#print axioms simpsonLeftKernel
#print axioms simpsonRightKernel
#print axioms integral_simpsonLeftKernel
#print axioms integral_simpsonRightKernel
#print axioms simpson_sub_integral_eq_integral_kernels_mul
#print axioms abs_simpson_sub_integral_le

end GeoLean.Numerics.SimpsonError
