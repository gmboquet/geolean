import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Unnormalized two-dimensional finite Fourier transforms

The forward transform uses the counting measure.  The inverse is deliberately
split into a normalized inverse and the same unnormalized sum without its two
size factors.  This keeps transform-library conventions separate from a
source formula that prints no normalization.
-/

namespace GeoLean.Numerics.FiniteFourier2D

open scoped BigOperators
open ZMod

noncomputable section

variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

/-- Unnormalized forward transform, with both finite sums written explicitly. -/
def unnormalizedForward (x : ZMod N₁ → ZMod N₂ → ℂ) (m : ZMod N₁) (n : ZMod N₂) : ℂ :=
  ∑ t : ZMod N₂, ∑ s : ZMod N₁,
    stdAddChar (-(s * m)) * stdAddChar (-(t * n)) * x s t

/-- The two normalized one-dimensional inverses, applied in reverse order. -/
def normalizedInverse (A : ZMod N₁ → ZMod N₂ → ℂ) (s : ZMod N₁) (t : ZMod N₂) : ℂ :=
  𝓕⁻ (fun m => 𝓕⁻ (A m) t) s

/-- Full-grid inverse sum with no normalization factor. -/
def unnormalizedInverse (A : ZMod N₁ → ZMod N₂ → ℂ) (s : ZMod N₁) (t : ZMod N₂) : ℂ :=
  ∑ m : ZMod N₁, ∑ n : ZMod N₂,
    stdAddChar (s * m) * stdAddChar (t * n) * A m n

/-- The nested transform is an iterated mathlib `ZMod.dft`. -/
theorem unnormalizedForward_eq_dft (x : ZMod N₁ → ZMod N₂ → ℂ)
    (m : ZMod N₁) (n : ZMod N₂) :
    unnormalizedForward x m n = 𝓕 (fun t => 𝓕 (fun s => x s t) m) n := by
  simp only [unnormalizedForward, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- The normalized full-grid inverse exactly undoes the unnormalized forward
transform.  This is a full-grid identity, not a truncated-series identity. -/
theorem normalizedInverse_forward (x : ZMod N₁ → ZMod N₂ → ℂ) :
    normalizedInverse (unnormalizedForward x) = x := by
  have hforward : unnormalizedForward x =
      (fun m n => 𝓕 (fun t => 𝓕 (fun s => x s t) m) n) := by
    funext m n
    exact unnormalizedForward_eq_dft x m n
  unfold normalizedInverse
  rw [hforward]
  simp only [LinearEquiv.symm_apply_apply]

/-- Expanding the two library inverses exposes exactly the factors
`1 / N₁` and `1 / N₂`. -/
theorem normalizedInverse_eq_scaled_unnormalizedInverse
    (A : ZMod N₁ → ZMod N₂ → ℂ) (s : ZMod N₁) (t : ZMod N₂) :
    normalizedInverse A s t =
      (N₁ : ℂ)⁻¹ * (N₂ : ℂ)⁻¹ * unnormalizedInverse A s t := by
  simp only [normalizedInverse, unnormalizedInverse, ZMod.invDFT_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_comm s m, mul_comm t n]
  ring

/-- Consequently, the unnormalized full-grid inverse is `N₁ * N₂` times the
original array.  The factor is proved, not silently inserted into a source. -/
theorem unnormalizedInverse_forward (x : ZMod N₁ → ZMod N₂ → ℂ)
    (s : ZMod N₁) (t : ZMod N₂) :
    unnormalizedInverse (unnormalizedForward x) s t = (N₁ * N₂ : ℕ) * x s t := by
  have h := congrFun (congrFun (normalizedInverse_forward x) s) t
  rw [normalizedInverse_eq_scaled_unnormalizedInverse] at h
  have hN₁ : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₁)
  have hN₂ : (N₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₂)
  have hprod : (N₁ : ℂ) * N₂ * ((N₁ : ℂ)⁻¹ * (N₂ : ℂ)⁻¹) = 1 := by
    field_simp
  push_cast
  calc
    unnormalizedInverse (unnormalizedForward x) s t =
        1 * unnormalizedInverse (unnormalizedForward x) s t := by rw [one_mul]
    _ = ((N₁ : ℂ) * N₂ * ((N₁ : ℂ)⁻¹ * (N₂ : ℂ)⁻¹)) *
          unnormalizedInverse (unnormalizedForward x) s t := by rw [hprod]
    _ = (N₁ : ℂ) * N₂ *
          ((N₁ : ℂ)⁻¹ * (N₂ : ℂ)⁻¹ * unnormalizedInverse (unnormalizedForward x) s t) := by
            ring
    _ = (N₁ : ℂ) * N₂ * x s t := by rw [h]

/-- The DC forward coefficient is exactly the unnormalized sum of all samples. -/
theorem unnormalizedForward_dc (x : ZMod N₁ → ZMod N₂ → ℂ) :
    unnormalizedForward x 0 0 = ∑ t : ZMod N₂, ∑ s : ZMod N₁, x s t := by
  simp [unnormalizedForward]

end

end GeoLean.Numerics.FiniteFourier2D
