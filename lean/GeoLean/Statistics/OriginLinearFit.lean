import Mathlib

/-!
# Scalar least squares through the origin

The coefficient minimizing squared error for a fixed predictor is unique
when the predictor sum of squares is positive. A fixed predictor also
gives a direct deterministic response perturbation bound.
-/

namespace GeoLean.Statistics.OriginLinearFit

open scoped BigOperators

variable {Sample : Type*} [Fintype Sample]

noncomputable def predictorEnergy (x : Sample → ℝ) : ℝ := ∑ i, x i ^ 2

noncomputable def coefficient (x y : Sample → ℝ) : ℝ :=
  (∑ i, x i * y i) / predictorEnergy x

def loss (x y : Sample → ℝ) (slope : ℝ) : ℝ :=
  ∑ i, (y i - slope * x i) ^ 2

theorem loss_decomposition (x y : Sample → ℝ) (slope : ℝ)
    (henergy : 0 < predictorEnergy x) :
    loss x y slope = loss x y (coefficient x y) +
      predictorEnergy x * (slope - coefficient x y) ^ 2 := by
  let fit := coefficient x y
  have hn : (∑ i, x i * y i) = predictorEnergy x * fit := by
    unfold fit coefficient
    field_simp
  have expansion (b : ℝ) :
      loss x y b = (∑ i, y i ^ 2) - 2 * b * (∑ i, x i * y i) +
        b ^ 2 * predictorEnergy x := by
    unfold loss predictorEnergy
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [expansion, expansion, hn]
  ring

theorem strict_loss_increase (x y : Sample → ℝ) (slope : ℝ)
    (henergy : 0 < predictorEnergy x) (hnew : slope ≠ coefficient x y) :
    loss x y (coefficient x y) < loss x y slope := by
  rw [loss_decomposition x y slope henergy]
  have hpos := mul_pos henergy (sq_pos_of_ne_zero (sub_ne_zero.mpr hnew))
  linarith

theorem coefficient_error_bound (x y perturbed : Sample → ℝ) (error : ℝ)
    (henergy : 0 < predictorEnergy x) (herror : ∀ i, |perturbed i - y i| ≤ error) :
    |coefficient x perturbed - coefficient x y| ≤
      (∑ i, |x i|) * error / predictorEnergy x := by
  unfold coefficient
  rw [← sub_div, abs_div, abs_of_pos henergy, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ henergy.le
  calc
    _ ≤ ∑ i, |x i * perturbed i - x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (herror i) (abs_nonneg _)

#print axioms loss_decomposition
#print axioms strict_loss_increase
#print axioms coefficient_error_bound

end GeoLean.Statistics.OriginLinearFit
