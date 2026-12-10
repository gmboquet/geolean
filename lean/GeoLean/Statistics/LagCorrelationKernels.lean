import GeoLean.Statistics.AutoregressiveCovariance
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Positive definite lag-correlation kernels on a finite integer grid

The exponential kernel has the AR(1) innovation factorization. The
reciprocal kernel integrates the exponential kernel over positive decay
rates. The damped oscillation is a positive sum of an exponential
kernel and two diagonal congruences of that kernel.
-/

namespace GeoLean.Statistics.LagCorrelationKernels

open Matrix MeasureTheory Set
open scoped BigOperators

noncomputable section

theorem cast_lag (i j : ℕ) : (i.dist j : ℝ) = |(i : ℝ) - j| := by
  rcases le_total i j with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

def exponential (r : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Real.exp (-|(i.val : ℝ) - j.val| / r)

theorem exponential_factor (r : ℝ) (n : ℕ) :
    exponential r n = AutoregressiveCovariance.kernel (Real.exp (-(1 / r))) n := by
  ext i j
  simp only [exponential, AutoregressiveCovariance.kernel, Matrix.of_apply]
  rw [← Real.exp_nat_mul, cast_lag]
  congr 1
  ring

theorem exponential_posDef {r : ℝ} (hr : 0 < r) (n : ℕ) : (exponential r n).PosDef := by
  rw [exponential_factor]
  apply AutoregressiveCovariance.positive_definite
  have h : Real.exp (-(1 / r)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr hr))
  have hp : 0 < Real.exp (-(1 / r)) := Real.exp_pos _
  simpa using (sq_lt_sq₀ hp.le zero_le_one).mpr h

def reciprocal (r : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (1 + |(i.val : ℝ) - j.val| / r)⁻¹

theorem reciprocal_mixture {r : ℝ} (hr : 0 < r) {n : ℕ} (i j : Fin n) :
    reciprocal r n i j = ∫ t in Ioi (0 : ℝ),
      Real.exp (-(1 + |(i.val : ℝ) - j.val| / r) * t) := by
  have hc : 0 < 1 + |(i.val : ℝ) - j.val| / r := by positivity
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc), mul_zero, Real.exp_zero]
  change (1 + |(i.val : ℝ) - j.val| / r)⁻¹ = -1 / -(1 + |(i.val : ℝ) - j.val| / r)
  rw [neg_div_neg_eq, one_div]

theorem reciprocal_posDef {r : ℝ} (hr : 0 < r) (n : ℕ) : (reciprocal r n).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, reciprocal, Matrix.of_apply, abs_sub_comm]
  · intro x hx
    let term := fun (i j : Fin n) (t : ℝ) =>
      x i * x j * Real.exp (-(1 + |(i.val : ℝ) - j.val| / r) * t)
    let f := fun t => ∑ i, ∑ j, term i j t
    have hi (i j : Fin n) : IntegrableOn (term i j) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -(1 + |(i.val : ℝ) - j.val| / r))
        (neg_lt_zero.mpr (by positivity)) 0).const_mul _
    have hf : IntegrableOn f (Ioi 0) :=
      integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hi i j
    have hterm (i j : Fin n) :
        (∫ t in Ioi 0, term i j t) = x i * x j * reciprocal r n i j := by
      unfold term
      rw [integral_const_mul, ← reciprocal_mixture hr]
    have hinner (i : Fin n) :
        (∫ t in Ioi 0, ∑ j, term i j t) = ∑ j, ∫ t in Ioi 0, term i j t :=
      integral_finset_sum _ fun j _ => hi i j
    have hrep : (star x) ⬝ᵥ ((reciprocal r n) *ᵥ x) = ∫ t in Ioi 0, f t := by
      unfold f
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
      simp only [hinner, hterm, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, star_trivial]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hpos (t : ℝ) (ht : t ∈ Ioi 0) : 0 < f t := by
      have hE := (exponential_posDef (div_pos hr ht) n).2 x hx
      have hterm' (i j : Fin n) : term i j t =
          Real.exp (-t) * (x i * (exponential (r / t) n i j * x j)) := by
        unfold term
        simp only [exponential, Matrix.of_apply]
        have he : Real.exp (-(1 + |(i.val : ℝ) - j.val| / r) * t) =
            Real.exp (-t) * Real.exp (-|(i.val : ℝ) - j.val| / (r / t)) := by
          rw [← Real.exp_add]
          congr 1
          rw [div_div_eq_mul_div]
          ring
        rw [he]
        ring
      simp_rw [f, hterm', ← Finset.mul_sum]
      apply mul_pos (Real.exp_pos _)
      simpa only [dotProduct, mulVec, star_trivial, Finset.mul_sum] using hE
    rw [hrep, integral_pos_iff_support_of_nonneg_ae ?_ hf]
    · have hs : Ioi (0 : ℝ) ⊆ Function.support f := fun t ht => (hpos t ht).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hs)
      rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
      exact (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).measure_pos volume nonempty_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hpos t ht).le

def oscillatory (r ω w : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    exponential r n i j * (1 - w + w * Real.cos (|(i.val : ℝ) - j.val| * ω))

theorem oscillatory_posDef {r ω w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (hw' : w < 1) (n : ℕ) :
    (oscillatory r ω w n).PosDef := by
  let A := exponential r n
  let C := diagonal (fun i : Fin n => Real.cos (i.val * ω))
  let S := diagonal (fun i : Fin n => Real.sin (i.val * ω))
  have hC : (C * A * Cᴴ).PosSemidef := (exponential_posDef hr n).posSemidef.mul_mul_conjTranspose_same C
  have hS : (S * A * Sᴴ).PosSemidef := (exponential_posDef hr n).posSemidef.mul_mul_conjTranspose_same S
  have hbase : ((1 - w) • A).PosDef := (exponential_posDef hr n).smul (sub_pos.mpr hw')
  have hweighted : (w • (C * A * Cᴴ + S * A * Sᴴ)).PosSemidef := (hC.add hS).smul hw
  have he : oscillatory r ω w n = (1 - w) • A + w • (C * A * Cᴴ + S * A * Sᴴ) := by
    ext i j
    simp only [oscillatory, Matrix.of_apply, A, C, S, Matrix.add_apply, Matrix.smul_apply,
      conjTranspose_eq_transpose_of_trivial, diagonal_transpose, mul_diagonal, diagonal_mul, smul_eq_mul]
    have hc : Real.cos (|(i.val : ℝ) - j.val| * ω) =
        Real.cos (i.val * ω) * Real.cos (j.val * ω) +
          Real.sin (i.val * ω) * Real.sin (j.val * ω) := by
      rw [← Real.cos_sub, ← sub_mul]
      by_cases h : 0 ≤ (i.val : ℝ) - j.val
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos (le_of_not_ge h), neg_mul, Real.cos_neg]
    rw [hc]
    ring
  rw [he]
  exact hbase.add_posSemidef hweighted

end

end GeoLean.Statistics.LagCorrelationKernels
