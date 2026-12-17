import Mathlib.Tactic

/-!
# Symmetric algebraic balance in two dimensions

Eliminating a storage-free state can leave a balance of the form
`A v = b`. The matrix studied here is the sum of an isotropic coefficient
times the identity and weighted outer products of directions. For unit
directions the outer products are orthogonal projectors. The results depend
only on the algebraic balance. They do not establish how to select the
directions, weights, or forcing for a physical system.
-/

namespace GeoLean.Numerics.ProjectedBalance2D

open scoped BigOperators

noncomputable section

structure Symmetric2 where
  xx : ℝ
  xy : ℝ
  yy : ℝ

namespace Symmetric2

def determinant (A : Symmetric2) : ℝ :=
  A.xx * A.yy - A.xy ^ 2

def act (A : Symmetric2) (v : ℝ × ℝ) : ℝ × ℝ :=
  (A.xx * v.1 + A.xy * v.2, A.xy * v.1 + A.yy * v.2)

def cramer (A : Symmetric2) (b : ℝ × ℝ) : ℝ × ℝ :=
  ((A.yy * b.1 - A.xy * b.2) / A.determinant,
   (A.xx * b.2 - A.xy * b.1) / A.determinant)

theorem act_cramer (A : Symmetric2) (b : ℝ × ℝ) (nonsingular : A.determinant ≠ 0) :
    A.act (A.cramer b) = b := by
  apply Prod.ext
  · simp only [act, cramer]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply (div_eq_iff nonsingular).2
    unfold determinant
    ring
  · simp only [act, cramer]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply (div_eq_iff nonsingular).2
    unfold determinant
    ring

theorem cramer_residual_zero (A : Symmetric2) (b : ℝ × ℝ) (nonsingular : A.determinant ≠ 0) :
    ((A.act (A.cramer b)).1 - b.1, (A.act (A.cramer b)).2 - b.2) = (0, 0) := by
  rw [A.act_cramer b nonsingular]
  simp

def adjugate (A : Symmetric2) : Symmetric2 :=
  ⟨A.yy, -A.xy, A.xx⟩

theorem adjugate_act (A : Symmetric2) (v : ℝ × ℝ) :
    A.adjugate.act (A.act v) = (A.determinant * v.1, A.determinant * v.2) := by
  apply Prod.ext <;> simp only [act, adjugate, determinant] <;> ring

theorem act_injective (A : Symmetric2) (nonsingular : A.determinant ≠ 0) :
    Function.Injective A.act := by
  intro v w equal
  have scaled : (A.determinant * v.1, A.determinant * v.2) =
      (A.determinant * w.1, A.determinant * w.2) := by
    rw [← A.adjugate_act v, ← A.adjugate_act w, equal]
  exact Prod.ext (mul_left_cancel₀ nonsingular (congrArg Prod.fst scaled))
    (mul_left_cancel₀ nonsingular (congrArg Prod.snd scaled))

theorem existsUnique_solution (A : Symmetric2) (b : ℝ × ℝ) (nonsingular : A.determinant ≠ 0) :
    ∃! v, A.act v = b := by
  refine ⟨A.cramer b, A.act_cramer b nonsingular, ?_⟩
  intro v balance
  exact A.act_injective nonsingular (balance.trans (A.act_cramer b nonsingular).symm)

end Symmetric2

variable {ι : Type*}

private def xx (w : ι → ℝ) (n : ι → ℝ × ℝ) (i : ι) : ℝ :=
  w i * (n i).1 ^ 2

private def xy (w : ι → ℝ) (n : ι → ℝ × ℝ) (i : ι) : ℝ :=
  w i * (n i).1 * (n i).2

private def yy (w : ι → ℝ) (n : ι → ℝ × ℝ) (i : ι) : ℝ :=
  w i * (n i).2 ^ 2

def cross (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

def dot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- The matrix \(\mu I + \sum_i w_i n_i n_i^T\) in component form. -/
def projected (s : Finset ι) (w : ι → ℝ) (n : ι → ℝ × ℝ) (μ : ℝ) : Symmetric2 :=
  ⟨μ + (∑ i ∈ s, xx w n i), (∑ i ∈ s, xy w n i), μ + (∑ i ∈ s, yy w n i)⟩

theorem act_projected (s : Finset ι) (w : ι → ℝ) (n : ι → ℝ × ℝ) (μ : ℝ) (v : ℝ × ℝ) :
    (projected s w n μ).act v =
      (μ * v.1 + (∑ i ∈ s, w i * dot (n i) v * (n i).1),
       μ * v.2 + (∑ i ∈ s, w i * dot (n i) v * (n i).2)) := by
  apply Prod.ext
  · calc
      _ = μ * v.1 + ((∑ i ∈ s, xx w n i * v.1) + (∑ i ∈ s, xy w n i * v.2)) := by
        simp only [Symmetric2.act, projected, ← Finset.sum_mul]
        ring
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply congrArg (fun y : ℝ => μ * v.1 + y)
        apply Finset.sum_congr rfl
        intro i _
        unfold xx xy dot
        ring
  · calc
      _ = μ * v.2 + ((∑ i ∈ s, xy w n i * v.1) + (∑ i ∈ s, yy w n i * v.2)) := by
        simp only [Symmetric2.act, projected, ← Finset.sum_mul]
        ring
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply congrArg (fun y : ℝ => μ * v.2 + y)
        apply Finset.sum_congr rfl
        intro i _
        unfold xy yy dot
        ring

def pairContribution (w : ι → ℝ) (n : ι → ℝ × ℝ) (i j : ι) : ℝ :=
  w i * w j * cross (n i) (n j) ^ 2

private theorem double_sum_products (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, f i * g j) = (∑ i ∈ s, f i) * (∑ j ∈ s, g j) := by
  calc
    _ = ∑ i ∈ s, f i * (∑ j ∈ s, g j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem double_sum_scaled_products (s : Finset ι) (f g : ι → ℝ) (k : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, k * (f i * g j)) = k * ((∑ i ∈ s, f i) * (∑ j ∈ s, g j)) := by
  calc
    _ = k * (∑ i ∈ s, ∑ j ∈ s, f i * g j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = _ := by rw [double_sum_products]

private theorem pairContribution_expand (w : ι → ℝ) (n : ι → ℝ × ℝ) (i j : ι) :
    pairContribution w n i j =
      xx w n i * yy w n j + yy w n i * xx w n j - 2 * (xy w n i * xy w n j) := by
  unfold pairContribution cross xx xy yy
  ring

private theorem sum_pairContribution (s : Finset ι) (w : ι → ℝ) (n : ι → ℝ × ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, pairContribution w n i j) =
      ((∑ i ∈ s, xx w n i) * (∑ i ∈ s, yy w n i)) +
      ((∑ i ∈ s, yy w n i) * (∑ i ∈ s, xx w n i)) -
      2 * ((∑ i ∈ s, xy w n i) * (∑ i ∈ s, xy w n i)) := by
  simp only [pairContribution_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [double_sum_products s (xx w n) (yy w n), double_sum_products s (yy w n) (xx w n),
    double_sum_scaled_products s (xy w n) (xy w n) 2]

/-- Each squared cross product detects one independent pair of directions.
The factor of one half accounts for both pair orientations in the sum. -/
theorem determinant_projected (s : Finset ι) (w : ι → ℝ) (n : ι → ℝ × ℝ) (μ : ℝ) :
    (projected s w n μ).determinant =
      μ ^ 2 + μ * (∑ i ∈ s, w i * ((n i).1 ^ 2 + (n i).2 ^ 2)) +
      (∑ i ∈ s, ∑ j ∈ s, pairContribution w n i j) / 2 := by
  change (μ + (∑ i ∈ s, xx w n i)) * (μ + ∑ i ∈ s, yy w n i)
    - (∑ i ∈ s, xy w n i) ^ 2 = _
  rw [sum_pairContribution]
  simp only [mul_add, Finset.sum_add_distrib]
  unfold xx xy yy
  ring

private theorem pairContribution_nonneg (w : ι → ℝ) (n : ι → ℝ × ℝ) (i j : ι)
    (wi : 0 ≤ w i) (wj : 0 ≤ w j) : 0 ≤ pairContribution w n i j :=
  mul_nonneg (mul_nonneg wi wj) (sq_nonneg _)

private theorem sum_weight_norm_nonneg (s : Finset ι) (w : ι → ℝ) (n : ι → ℝ × ℝ)
    (weights : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s, w i * ((n i).1 ^ 2 + (n i).2 ^ 2) :=
  Finset.sum_nonneg fun i hi =>
    mul_nonneg (weights i hi) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem determinant_ge_isotropic_square (s : Finset ι) (w : ι → ℝ) (n : ι → ℝ × ℝ) (μ : ℝ)
    (isotropic : 0 ≤ μ) (weights : ∀ i ∈ s, 0 ≤ w i) :
    μ ^ 2 ≤ (projected s w n μ).determinant := by
  have traceTerm := mul_nonneg isotropic (sum_weight_norm_nonneg s w n weights)
  have pairs : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, pairContribution w n i j :=
    Finset.sum_nonneg fun i hi =>
      Finset.sum_nonneg fun j hj => pairContribution_nonneg w n i j (weights i hi) (weights j hj)
  rw [determinant_projected]
  linarith only [traceTerm, pairs]

theorem determinant_pos_of_isotropic (s : Finset ι) (w : ι → ℝ) (n : ι → ℝ × ℝ) (μ : ℝ)
    (isotropic : 0 < μ) (weights : ∀ i ∈ s, 0 ≤ w i) :
    0 < (projected s w n μ).determinant :=
  (sq_pos_of_ne_zero (ne_of_gt isotropic)).trans_le
    (determinant_ge_isotropic_square s w n μ isotropic.le weights)

/-- A positively weighted nonparallel pair suffices even without isotropic
transport. The directions may be normalized, as in a pair of projectors. -/
theorem determinant_pos_of_nonparallel (s : Finset ι) (w : ι → ℝ) (n : ι → ℝ × ℝ) (μ : ℝ)
    (isotropic : 0 ≤ μ) (weights : ∀ k ∈ s, 0 ≤ w k) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (wi : 0 < w i) (wj : 0 < w j)
    (independent : cross (n i) (n j) ≠ 0) :
    0 < (projected s w n μ).determinant := by
  have onePair : 0 < pairContribution w n i j :=
    mul_pos (mul_pos wi wj) (sq_pos_of_ne_zero independent)
  have pairBound : pairContribution w n i j ≤ ∑ a ∈ s, ∑ b ∈ s, pairContribution w n a b := by
    calc
      _ ≤ ∑ b ∈ s, pairContribution w n i b :=
        Finset.single_le_sum (fun b hb => pairContribution_nonneg w n i b wi.le (weights b hb)) hj
      _ ≤ _ := Finset.single_le_sum
        (fun a ha => Finset.sum_nonneg fun b hb => pairContribution_nonneg w n a b (weights a ha) (weights b hb)) hi
  have traceTerm := mul_nonneg isotropic (sum_weight_norm_nonneg s w n weights)
  have pairs := onePair.trans_le pairBound
  rw [determinant_projected]
  linarith only [sq_nonneg μ, traceTerm, pairs]

#print axioms Symmetric2.cramer_residual_zero
#print axioms Symmetric2.existsUnique_solution
#print axioms act_projected
#print axioms determinant_projected
#print axioms determinant_pos_of_isotropic
#print axioms determinant_pos_of_nonparallel

end

end GeoLean.Numerics.ProjectedBalance2D
