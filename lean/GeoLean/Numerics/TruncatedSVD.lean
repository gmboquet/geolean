import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Explicit finite real truncated-SVD algebra

This module uses a thin real decomposition `M = U * diag w * Vᵀ`, with
`U : Matrix m n ℝ`, `V : Matrix n n ℝ`, and `Uᵀ * U = Vᵀ * V = 1`.
The retained predicate includes positivity, so zero and negative entries are
always discarded.  The cutoff comparison is strict and is part of every
definition.  No ordinary invertibility, uniqueness, stability, convergence, or
statistical optimality is asserted.
-/

namespace GeoLean.Numerics.TruncatedSVD

open scoped BigOperators Matrix

variable {m n : Type*} [Fintype m] [Fintype n]
variable [DecidableEq m] [DecidableEq n]

/-- A singular weight is retained exactly when it is positive and strictly
above the supplied cutoff. -/
def Retained (cutoff : ℝ) (w : n → ℝ) (i : n) : Prop :=
  0 < w i ∧ cutoff < w i

/-- The zero-one diagonal mask selected by the cutoff. -/
noncomputable def retainedMask (cutoff : ℝ) (w : n → ℝ) (i : n) : ℝ := by
  classical exact if Retained cutoff w i then 1 else 0

/-- Reciprocate retained weights and zero every other weight. -/
noncomputable def truncatedReciprocal (cutoff : ℝ) (w : n → ℝ) (i : n) : ℝ := by
  classical exact if Retained cutoff w i then (w i)⁻¹ else 0

/-- Keep retained singular values and zero every other singular value. -/
noncomputable def truncatedSingularValue (cutoff : ℝ) (w : n → ℝ) (i : n) : ℝ := by
  classical exact if Retained cutoff w i then w i else 0

/-- The exact number of retained diagonal weights. -/
noncomputable def retainedRank (cutoff : ℝ) (w : n → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i => Retained cutoff w i).card

/-- Relative cutoff `ratio * dominant`; no floating-point tolerance is hidden. -/
def relativeCutoff (ratio dominant : ℝ) : ℝ := ratio * dominant

/-- The article's typical, not universal, `10⁻⁷` relative cutoff. -/
noncomputable def sourceRelativeCutoff (dominant : ℝ) : ℝ :=
  relativeCutoff (1 / 10 ^ 7) dominant

/-- The truncated SVD generalized inverse `V * diag(w⁺) * Uᵀ`. -/
noncomputable def pseudoinverse (U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ) : Matrix n m ℝ :=
  V * Matrix.diagonal (truncatedReciprocal cutoff w) * U.transpose

/-- The image-space orthogonal projector onto retained left singular vectors. -/
noncomputable def leftProjector (U : Matrix m n ℝ) (cutoff : ℝ) (w : n → ℝ) :
    Matrix m m ℝ :=
  U * Matrix.diagonal (retainedMask cutoff w) * U.transpose

/-- The coefficient-space orthogonal projector onto retained right vectors. -/
noncomputable def rightProjector (V : Matrix n n ℝ) (cutoff : ℝ) (w : n → ℝ) :
    Matrix n n ℝ :=
  V * Matrix.diagonal (retainedMask cutoff w) * V.transpose

/-- The rank-`retainedRank` matrix obtained after zeroing discarded weights. -/
noncomputable def truncatedMatrix (U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ) : Matrix m n ℝ :=
  U * Matrix.diagonal (truncatedSingularValue cutoff w) * V.transpose

/-- Applying the generalized inverse to observations gives Eq. (2.6)'s
coefficient solution, and likewise applies to the change system. -/
noncomputable def coefficientSolution (U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ) (b : m → ℝ) : n → ℝ :=
  pseudoinverse U V cutoff w *ᵥ b

omit [Fintype n] [DecidableEq n] in
@[simp] theorem singular_mul_truncatedReciprocal (cutoff : ℝ) (w : n → ℝ) (i : n) :
    w i * truncatedReciprocal cutoff w i = retainedMask cutoff w i := by
  by_cases h : Retained cutoff w i
  · simp [truncatedReciprocal, retainedMask, h, ne_of_gt h.1]
  · simp [truncatedReciprocal, retainedMask, h]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem truncatedReciprocal_mul_singular (cutoff : ℝ) (w : n → ℝ) (i : n) :
    truncatedReciprocal cutoff w i * w i = retainedMask cutoff w i := by
  rw [mul_comm, singular_mul_truncatedReciprocal]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem retainedMask_mul_singular (cutoff : ℝ) (w : n → ℝ) (i : n) :
    retainedMask cutoff w i * w i = truncatedSingularValue cutoff w i := by
  by_cases h : Retained cutoff w i <;>
    simp [retainedMask, truncatedSingularValue, h]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem retainedMask_mul_reciprocal (cutoff : ℝ) (w : n → ℝ) (i : n) :
    retainedMask cutoff w i * truncatedReciprocal cutoff w i =
      truncatedReciprocal cutoff w i := by
  by_cases h : Retained cutoff w i <;>
    simp [retainedMask, truncatedReciprocal, h]

omit [DecidableEq n] in
theorem retainedRank_le_card (cutoff : ℝ) (w : n → ℝ) :
    retainedRank cutoff w ≤ Fintype.card n := by
  classical
  exact Finset.card_filter_le _ _ |>.trans (Finset.card_le_univ _)

theorem sourceRelativeCutoff_value :
    sourceRelativeCutoff 1 = 1 / 10000000 := by
  norm_num [sourceRelativeCutoff, relativeCutoff]

/-- Eq. (2.5) composed with the SVD gives the retained left projector. -/
theorem matrix_mul_pseudoinverse (M U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ)
    (hM : M = U * Matrix.diagonal w * V.transpose)
    (hV : V.transpose * V = 1) :
    M * pseudoinverse U V cutoff w = leftProjector U cutoff w := by
  rw [hM]
  unfold pseudoinverse leftProjector
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.transpose V, hV, Matrix.one_mul]
  rw [← Matrix.mul_assoc (Matrix.diagonal w)
    (Matrix.diagonal (truncatedReciprocal cutoff w)),
    Matrix.diagonal_mul_diagonal]
  rw [show (fun i => w i * truncatedReciprocal cutoff w i) = retainedMask cutoff w by
    funext i
    exact singular_mul_truncatedReciprocal cutoff w i]

/-- The reverse composition is the retained right projector. -/
theorem pseudoinverse_mul_matrix (M U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ)
    (hM : M = U * Matrix.diagonal w * V.transpose)
    (hU : U.transpose * U = 1) :
    pseudoinverse U V cutoff w * M = rightProjector V cutoff w := by
  rw [hM]
  unfold pseudoinverse rightProjector
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.transpose U, hU, Matrix.one_mul]
  rw [← Matrix.mul_assoc (Matrix.diagonal (truncatedReciprocal cutoff w))
    (Matrix.diagonal w), Matrix.diagonal_mul_diagonal]
  rw [show (fun i => truncatedReciprocal cutoff w i * w i) = retainedMask cutoff w by
    funext i
    exact truncatedReciprocal_mul_singular cutoff w i]

/-- First Moore–Penrose identity, relative to the explicitly truncated matrix. -/
theorem matrix_pseudoinverse_matrix (M U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ)
    (hM : M = U * Matrix.diagonal w * V.transpose)
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) :
    M * pseudoinverse U V cutoff w * M = truncatedMatrix U V cutoff w := by
  rw [matrix_mul_pseudoinverse M U V cutoff w hM hV, hM]
  unfold leftProjector truncatedMatrix
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.transpose U, hU, Matrix.one_mul]
  rw [← Matrix.mul_assoc (Matrix.diagonal (retainedMask cutoff w))
    (Matrix.diagonal w), Matrix.diagonal_mul_diagonal]
  rw [show (fun i => retainedMask cutoff w i * w i) =
      truncatedSingularValue cutoff w by
    funext i
    exact retainedMask_mul_singular cutoff w i]

/-- Second Moore–Penrose identity for the declared truncation. -/
theorem pseudoinverse_matrix_pseudoinverse (M U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ)
    (hM : M = U * Matrix.diagonal w * V.transpose)
    (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) :
    pseudoinverse U V cutoff w * M * pseudoinverse U V cutoff w =
      pseudoinverse U V cutoff w := by
  rw [pseudoinverse_mul_matrix M U V cutoff w hM hU]
  unfold rightProjector pseudoinverse
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.transpose V, hV, Matrix.one_mul]
  rw [← Matrix.mul_assoc (Matrix.diagonal (retainedMask cutoff w))
    (Matrix.diagonal (truncatedReciprocal cutoff w)),
    Matrix.diagonal_mul_diagonal]
  rw [show (fun i => retainedMask cutoff w i * truncatedReciprocal cutoff w i) =
      truncatedReciprocal cutoff w by
    funext i
    exact retainedMask_mul_reciprocal cutoff w i]

/-- Exact coefficient recovery is conditional on membership in the retained
right-singular subspace; discarded coefficients are deliberately not recovered. -/
theorem coefficient_reconstruction (M U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ) (W : n → ℝ)
    (hM : M = U * Matrix.diagonal w * V.transpose)
    (hU : U.transpose * U = 1)
    (hW : rightProjector V cutoff w *ᵥ W = W) :
    pseudoinverse U V cutoff w *ᵥ (M *ᵥ W) = W := by
  rw [Matrix.mulVec_mulVec, pseudoinverse_mul_matrix M U V cutoff w hM hU, hW]

/-- Exact observation recovery is conditional on membership in the retained
left-singular subspace; the general identity is only projection of `b`. -/
theorem observation_reconstruction (M U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ) (b : m → ℝ)
    (hM : M = U * Matrix.diagonal w * V.transpose)
    (hV : V.transpose * V = 1)
    (hb : leftProjector U cutoff w *ᵥ b = b) :
    M *ᵥ (pseudoinverse U V cutoff w *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, matrix_mul_pseudoinverse M U V cutoff w hM hV, hb]

/-- Without a retained-subspace premise, Eq. (2.6) has exactly this projected
forward identity, not an unconditional `M * W = b` claim. -/
theorem coefficientSolution_forward (M U : Matrix m n ℝ) (V : Matrix n n ℝ)
    (cutoff : ℝ) (w : n → ℝ) (b : m → ℝ)
    (hM : M = U * Matrix.diagonal w * V.transpose)
    (hV : V.transpose * V = 1) :
    M *ᵥ coefficientSolution U V cutoff w b = leftProjector U cutoff w *ᵥ b := by
  rw [coefficientSolution, Matrix.mulVec_mulVec,
    matrix_mul_pseudoinverse M U V cutoff w hM hV]

end GeoLean.Numerics.TruncatedSVD
