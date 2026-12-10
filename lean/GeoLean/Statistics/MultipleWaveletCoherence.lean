import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Algebraic definitions for multiple wavelet coherence

This module transcribes the spectral quadratic forms used by Hu and Si (2016).
It does not construct wavelet transforms or assert that arbitrary matrices are
estimated spectra.  Bounds on coherence are proved only after positive
(semi)definiteness hypotheses on the relevant spectral matrices.
-/

namespace GeoLean.Statistics.MultipleWaveletCoherence

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row of smoothed response--predictor cross-spectra in printed Eq. (2). -/
def crossRow (c : ι → ℂ) : Matrix (Fin 1) ι ℂ := fun _ j => c j

/-- The one-by-one response auto-spectrum matrix. -/
def responseMatrix (d : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => (d : ℂ)

/-- The augmented response/predictor spectral matrix used for the Schur bound. -/
def jointSpectrum (A : Matrix ι ι ℂ) (c : ι → ℂ) (d : ℝ) : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℂ :=
  Matrix.fromBlocks (responseMatrix d) (crossRow c) (crossRow c)ᴴ A

/-- Numerator of the squared multiple coherence in printed Eq. (3). -/
def explainedPower (A : Matrix ι ι ℂ) (c : ι → ℂ) : ℂ :=
  c ⬝ᵥ (A⁻¹ *ᵥ star c)

/-- Printed Eq. (3), with `d` denoting smoothed response auto-power. -/
def multipleCoherence (A : Matrix ι ι ℂ) (c : ι → ℂ) (d : ℝ) : ℂ :=
  explainedPower A c / (d : ℂ)

/-- Printed Eq. (4), the one-predictor squared coherence. -/
def bivariateCoherence (c : ℂ) (a d : ℝ) : ℂ :=
  c * conj c / ((a : ℂ) * (d : ℂ))

/-- Printed Eq. (5): scalar arctangent of imaginary part divided by real part. -/
def waveletPhase (z : ℂ) : ℝ := Real.arctan (z.im / z.re)

/-- Positive-definite predictor spectra make the Eq. (3) numerator nonnegative. -/
theorem explainedPower_nonneg (A : Matrix ι ι ℂ) (c : ι → ℂ) (hA : A.PosDef) :
    0 ≤ explainedPower A c := by
  letI := hA.isUnit.invertible
  simpa [explainedPower] using hA.inv.posSemidef.2 (star c)

/-- The Schur complement of a positive-semidefinite augmented spectrum bounds
explained response power by response auto-power. -/
theorem explainedPower_le_responsePower
    (A : Matrix ι ι ℂ) (c : ι → ℂ) (d : ℝ)
    (hA : A.PosDef) (hJoint : (jointSpectrum A c d).PosSemidef) :
    explainedPower A c ≤ (d : ℂ) := by
  letI := hA.isUnit.invertible
  have hSchur : (responseMatrix d - crossRow c * A⁻¹ * (crossRow c)ᴴ).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ (responseMatrix d) (crossRow c) hA).mp hJoint
  have hunit := hSchur.2 (fun _ => (1 : ℂ))
  have hunit' : (∑ i, ∑ j, c j * (A⁻¹ j i * conj (c i))) ≤ (d : ℂ) := by
    simpa [responseMatrix, crossRow, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Finset.sum_mul, mul_assoc] using hunit
  rw [Finset.sum_comm] at hunit'
  simpa [explainedPower, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hunit'

/-- Under positive predictor invertibility, positive response power, and joint
spectral positivity, printed Eq. (3) is real and lies between zero and one. -/
theorem multipleCoherence_mem_Icc
    (A : Matrix ι ι ℂ) (c : ι → ℂ) {d : ℝ} (hd : 0 < d)
    (hA : A.PosDef) (hJoint : (jointSpectrum A c d).PosSemidef) :
    0 ≤ multipleCoherence A c d ∧ multipleCoherence A c d ≤ 1 := by
  have hnum := explainedPower_nonneg A c hA
  have hupper := explainedPower_le_responsePower A c d hA hJoint
  have hnum_real : (explainedPower A c).im = 0 := (Complex.nonneg_iff.mp hnum).2.symm
  have hupper_re : (explainedPower A c).re ≤ d := by
    simpa using (Complex.le_def.mp hupper).1
  have hnum_eq : explainedPower A c = ((explainedPower A c).re : ℂ) := by
    apply Complex.ext <;> simp [hnum_real]
  rw [multipleCoherence, hnum_eq]
  norm_cast
  exact ⟨div_nonneg (Complex.nonneg_iff.mp hnum).1 hd.le, (div_le_one hd).2 hupper_re⟩

/-- For one predictor, the inverse-spectrum quadratic form in Eq. (3) reduces
exactly to the numerator in Eq. (4). -/
theorem explainedPower_fin_one (c : Fin 1 → ℂ) (a : ℝ) (ha : a ≠ 0) :
    explainedPower (fun _ _ => (a : ℂ)) c = c 0 * conj (c 0) / (a : ℂ) := by
  classical
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simp [explainedPower, Matrix.mulVec, dotProduct]
  field_simp

/-- Printed Eq. (3) specializes to printed Eq. (4) for one predictor. -/
theorem multipleCoherence_fin_one (c : Fin 1 → ℂ) {a d : ℝ} (ha : a ≠ 0) :
    multipleCoherence (fun _ _ => (a : ℂ)) c d = bivariateCoherence (c 0) a d := by
  rw [multipleCoherence, explainedPower_fin_one c a ha, bivariateCoherence]
  ring

/-- Eq. (4) is the real norm-squared ratio, embedded in the complex numbers. -/
theorem bivariateCoherence_eq_real (c : ℂ) (a d : ℝ) :
    bivariateCoherence c a d = ((Complex.normSq c / (a * d) : ℝ) : ℂ) := by
  rw [bivariateCoherence, Complex.mul_conj]
  norm_cast

/-- Inner-product form of the bivariate bound: the squared cross-spectrum is at
most the product of predictor and response auto-powers. -/
theorem bivariate_normSq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) :
    Complex.normSq ⟪y, x⟫_ℂ ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) y x
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 h
  simpa [Complex.normSq_eq_norm_sq, mul_pow, mul_comm (‖y‖ ^ 2)] using hsq

/-- With nonzero auto-powers, the inner-product specialization of Eq. (4) is
real and lies between zero and one. -/
theorem bivariateCoherence_inner_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    0 ≤ bivariateCoherence ⟪y, x⟫_ℂ (‖x‖ ^ 2) (‖y‖ ^ 2) ∧
      bivariateCoherence ⟪y, x⟫_ℂ (‖x‖ ^ 2) (‖y‖ ^ 2) ≤ 1 := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hden : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_pos (sq_pos_of_pos hxnorm) (sq_pos_of_pos hynorm)
  have hbound := bivariate_normSq_le x y
  rw [bivariateCoherence_eq_real]
  norm_cast
  exact ⟨div_nonneg (Complex.normSq_nonneg _) hden.le, (div_le_one hden).2 hbound⟩

/-- Printed Eq. (5) always uses the principal scalar-arctangent range. -/
theorem waveletPhase_mem_Ioo (z : ℂ) :
    -(Real.pi / 2) < waveletPhase z ∧ waveletPhase z < Real.pi / 2 := by
  exact Real.arctan_mem_Ioo _

end

end GeoLean.Statistics.MultipleWaveletCoherence
