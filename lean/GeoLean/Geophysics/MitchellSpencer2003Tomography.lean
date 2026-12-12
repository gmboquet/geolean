import GeoLean.Numerics.TruncatedSVD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Mitchell–Spencer (2003): conditional forward and truncated-SVD slice

Source: OA-GEO-W1527223577, Eqs. (2.1)–(2.12) and (3.1)–(3.4).
Only finite algebra and a source-defined line integral are formalized.  The
path/voxel identities, basis matrix, SVD factors, retained subspaces, baseline,
time ordering, common units, and positive denominators are explicit premises.
No Maxwell, finite-element, conventional time-integration, maximum-likelihood,
stability, convergence, observational-validation, or complete-paper claim is
made.  The printed `Nb = 750` and `30 × 12` statements remain inconsistent.
-/

namespace GeoLean.Geophysics.MitchellSpencer2003Tomography

open scoped BigOperators Matrix Interval
open GeoLean.Numerics.TruncatedSVD

/-- Eq. (2.1): slant TEC along a path parametrized by path distance on `[0,L]`.
The caller must supply integrable physical fields and a length-parametrized
satellite-to-receiver geometry; this definition supplies no ray tracer. -/
noncomputable def slantTEC {Point : Type*} (L : ℝ) (γ : ℝ → Point)
    (N : Point → ℝ) : ℝ :=
  ∫ s in 0..L, N (γ s)

/-- Coherent density, length, and TEC conversion scales.  In particular the
source's electrons/m³ and metres give electrons/m²; TECU conversion is not
inferred because the article does not print its numerical conversion. -/
def CoherentUnits (densityScale lengthScale tecScale : ℝ) : Prop :=
  0 < densityScale ∧ 0 < lengthScale ∧ tecScale = densityScale * lengthScale

/-- A constant density on a length-parametrized path integrates to `L * N`. -/
theorem slantTEC_constant {Point : Type*} (L : ℝ) (γ : ℝ → Point) (N : ℝ) :
    slantTEC L γ (fun _ => N) = L * N := by
  simp [slantTEC]

/-- Exact unit scaling for the constant-path case of Eq. (2.1). -/
theorem slantTEC_constant_unit_scaling {Point : Type*} (L : ℝ) (γ : ℝ → Point)
    (N densityScale lengthScale tecScale : ℝ)
    (hUnits : CoherentUnits densityScale lengthScale tecScale) :
    tecScale * slantTEC L γ (fun _ => N) =
      slantTEC (lengthScale * L) γ (fun _ => densityScale * N) := by
  rw [slantTEC_constant, slantTEC_constant, hUnits.2.2]
  ring

/-- Eq. (2.2): the finite voxel path-length forward operator. -/
def voxelForward {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) : m → ℝ :=
  A *ᵥ x

/-- Conditional composition of Eqs. (2.1) and (2.2).  Each voxel identity is
an explicit piecewise-constant/path-geometry premise, not a guessed quadrature
or satellite-coordinate construction. -/
theorem voxelForward_of_slant_integrals {Point m n : Type*} [Fintype m] [Fintype n]
    (L : m → ℝ) (γ : m → ℝ → Point) (N : Point → ℝ)
    (A : Matrix m n ℝ) (x : n → ℝ) (b : m → ℝ)
    (hObs : ∀ i, b i = slantTEC (L i) (γ i) N)
    (hVoxel : ∀ i, slantTEC (L i) (γ i) N = ∑ j, A i j * x j) :
    voxelForward A x = b := by
  funext i
  rw [voxelForward, Matrix.mulVec, dotProduct, ← hVoxel i, ← hObs i]

/-- Columns are the supplied finite basis functions evaluated at voxel points. -/
def basisMatrix {j n : Type*} (φ : n → j → ℝ) : Matrix j n ℝ :=
  fun i k => φ k i

/-- A finite separable horizontal/EOF basis.  The functions and normalization
are inputs; no spherical-harmonic degree or EOF profile is inferred. -/
def separableBasis {Horizontal Radial nh nr : Type*}
    (H : nh → Horizontal → ℝ) (E : nr → Radial → ℝ)
    (k : nh × nr) (q : Horizontal × Radial) : ℝ :=
  H k.1 q.1 * E k.2 q.2

/-- Matrix of the finite horizontal-times-radial-EOF basis. -/
def separableBasisMatrix {Horizontal Radial nh nr : Type*}
    (H : nh → Horizontal → ℝ) (E : nr → Radial → ℝ) :
    Matrix (Horizontal × Radial) (nh × nr) ℝ :=
  basisMatrix (separableBasis H E)

/-- Eq. (2.3), and Eqs. (2.9)–(2.10) with `D` in place of `A`. -/
def basisForward {m j n : Type*} [Fintype j] [Fintype n]
    (A : Matrix m j ℝ) (X : Matrix j n ℝ) (W : n → ℝ) : m → ℝ :=
  (A * X) *ᵥ W

/-- Eqs. (2.7) and (2.12): reconstruct voxel values from basis coefficients. -/
def voxelReconstruction {j n : Type*} [Fintype n]
    (X : Matrix j n ℝ) (W : n → ℝ) : j → ℝ :=
  X *ᵥ W

/-- Matrix associativity identifies `A(XW)` with `(AX)W`, including the printed
Eq. (2.6) parentheses and the Eq. (2.9)/(2.10) rewrite. -/
theorem basisForward_eq_voxel {m j n : Type*} [Fintype j] [Fintype n]
    (A : Matrix m j ℝ) (X : Matrix j n ℝ) (W : n → ℝ) :
    basisForward A X W = voxelForward A (voxelReconstruction X W) := by
  exact (Matrix.mulVec_mulVec W A X).symm

/-- If the basis has orthonormal columns, its coefficients are exactly `Xᵀx`.
This is a premise on the supplied basis, not a claim that the missing EOF data
have been reconstructed. -/
theorem coefficients_of_orthonormal_basis {j n : Type*} [Fintype j] [Fintype n]
    [DecidableEq n] (X : Matrix j n ℝ) (W : n → ℝ)
    (hX : X.transpose * X = 1) :
    X.transpose *ᵥ voxelReconstruction X W = W := by
  rw [voxelReconstruction, Matrix.mulVec_mulVec, hX, Matrix.one_mulVec]

/-- Eqs. (2.4)–(2.7): exact coefficient reconstruction on the retained right
singular subspace.  The same theorem applies to Eqs. (2.11)–(2.12) after
substituting `D`, `c`, and `G`. -/
theorem basis_coefficient_reconstruction {m j n : Type*}
    [Fintype m] [Fintype j] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m j ℝ) (X : Matrix j n ℝ) (M U : Matrix m n ℝ)
    (V : Matrix n n ℝ) (cutoff : ℝ) (w : n → ℝ) (b : m → ℝ) (W : n → ℝ)
    (hAX : A * X = M) (hM : M = U * Matrix.diagonal w * V.transpose)
    (hU : U.transpose * U = 1)
    (hb : b = M *ᵥ W) (hW : rightProjector V cutoff w *ᵥ W = W) :
    coefficientSolution U V cutoff w b = W := by
  have _hM : A * X = U * Matrix.diagonal w * V.transpose := hAX.trans hM
  rw [hb, coefficientSolution]
  exact coefficient_reconstruction M U V cutoff w W hM hU hW

/-- Without a retained-subspace premise, the forward result of Eqs. (2.4)–(2.6)
is exactly projection of the observations. -/
theorem basis_forward_projection {m j n : Type*}
    [Fintype m] [Fintype j] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m j ℝ) (X : Matrix j n ℝ) (M U : Matrix m n ℝ)
    (V : Matrix n n ℝ) (cutoff : ℝ) (w : n → ℝ) (b : m → ℝ)
    (hAX : A * X = M) (hM : M = U * Matrix.diagonal w * V.transpose)
    (hV : V.transpose * V = 1) :
    basisForward A X (coefficientSolution U V cutoff w b) =
      leftProjector U cutoff w *ᵥ b := by
  rw [basisForward, hAX]
  exact coefficientSolution_forward M U V cutoff w b hM hV

/-- Exact static forward reconstruction under consistency and retained-subspace
premises; no assertion is made about discarded coefficients. -/
theorem basis_forward_exact {m j n : Type*}
    [Fintype m] [Fintype j] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m j ℝ) (X : Matrix j n ℝ) (M U : Matrix m n ℝ)
    (V : Matrix n n ℝ) (cutoff : ℝ) (w : n → ℝ) (b : m → ℝ) (W : n → ℝ)
    (hAX : A * X = M) (hM : M = U * Matrix.diagonal w * V.transpose)
    (hU : U.transpose * U = 1)
    (hb : b = M *ᵥ W) (hW : rightProjector V cutoff w *ᵥ W = W) :
    basisForward A X (coefficientSolution U V cutoff w b) = b := by
  rw [basis_coefficient_reconstruction A X M U V cutoff w b W hAX hM hU hb hW,
    basisForward, hAX, hb]

/-- Static baseline plus a voxel change, with no differential evolution law. -/
def addChange {j : Type*} (baseline change : j → ℝ) : j → ℝ :=
  fun i => baseline i + change i

/-- Static baseline plus Eq. (2.12)'s basis-reconstructed change. -/
def addBasisChange {j n : Type*} [Fintype n]
    (baseline : j → ℝ) (X : Matrix j n ℝ) (G : n → ℝ) : j → ℝ :=
  addChange baseline (voxelReconstruction X G)

/-- With explicit endpoint ordering, aligned baseline, and supplied change
identity, static-plus-change reconstruction reaches the next algebraic frame.
The linear-change approximation itself remains an external modeling premise. -/
theorem addBasisChange_at_endpoint {j n : Type*} [Fintype n]
    (field : ℝ → j → ℝ) (t₀ t₁ : ℝ) (X : Matrix j n ℝ) (G : n → ℝ)
    (ht : t₀ < t₁)
    (hChange : voxelReconstruction X G = fun i => field t₁ i - field t₀ i) :
    addBasisChange (field t₀) X G = field t₁ := by
  have _ht := ht
  funext i
  have hi := congrFun hChange i
  simp only [addBasisChange, addChange, voxelReconstruction]
  change field t₀ i + (voxelReconstruction X G) i = field t₁ i
  rw [hi]
  ring

/-- Numerator shared by Eqs. (3.1)–(3.4), in common TEC units. -/
def signedError {Nb : ℕ} (binv biri : Fin Nb → ℝ) (i : Fin Nb) : ℝ :=
  binv i - biri i

/-- Eq. (3.1): mean signed vertical-TEC error. -/
noncomputable def meanSignedTECError {Nb : ℕ} (binv biri : Fin Nb → ℝ) : ℝ :=
  (1 / (Nb : ℝ)) * ∑ i, signedError binv biri i

/-- Eq. (3.2): mean absolute vertical-TEC error. -/
noncomputable def meanAbsoluteTECError {Nb : ℕ} (binv biri : Fin Nb → ℝ) : ℝ :=
  (1 / (Nb : ℝ)) * ∑ i, |signedError binv biri i|

/-- Eq. (3.3): mean of individual signed relative errors, multiplied by 100. -/
noncomputable def meanSignedPercentageError {Nb : ℕ} (binv biri : Fin Nb → ℝ) : ℝ :=
  (100 / (Nb : ℝ)) * ∑ i, signedError binv biri i / biri i

/-- Eq. (3.4): absolute value is on the numerator only; the denominator is the
original signed `biri i`, exactly as printed. -/
noncomputable def meanAbsolutePercentageError {Nb : ℕ} (binv biri : Fin Nb → ℝ) : ℝ :=
  (100 / (Nb : ℝ)) * ∑ i, |signedError binv biri i| / biri i

/-- The mean signed error is the difference of the two means. -/
theorem meanSignedTECError_eq_difference {Nb : ℕ} (binv biri : Fin Nb → ℝ) :
    meanSignedTECError binv biri =
      (1 / (Nb : ℝ)) * (∑ i, binv i) - (1 / (Nb : ℝ)) * (∑ i, biri i) := by
  unfold meanSignedTECError signedError
  rw [Finset.sum_sub_distrib]
  ring

/-- Eq. (3.2) is nonnegative for a nonempty paired sample. -/
theorem meanAbsoluteTECError_nonneg {Nb : ℕ} (hNb : 0 < Nb)
    (binv biri : Fin Nb → ℝ) : 0 ≤ meanAbsoluteTECError binv biri := by
  have hN : (0 : ℝ) < Nb := by exact_mod_cast hNb
  exact mul_nonneg (le_of_lt (one_div_pos.mpr hN))
    (Finset.sum_nonneg fun i _ => abs_nonneg (signedError binv biri i))

/-- The absolute mean signed TEC error is bounded by the mean absolute error. -/
theorem abs_meanSignedTECError_le {Nb : ℕ} (hNb : 0 < Nb)
    (binv biri : Fin Nb → ℝ) :
    |meanSignedTECError binv biri| ≤ meanAbsoluteTECError binv biri := by
  have hN : (0 : ℝ) < Nb := by exact_mod_cast hNb
  unfold meanSignedTECError meanAbsoluteTECError
  rw [abs_mul, abs_of_nonneg (le_of_lt (one_div_pos.mpr hN))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (le_of_lt (one_div_pos.mpr hN))

/-- Eq. (3.4) is nonnegative on the physically meaningful positive-TEC branch. -/
theorem meanAbsolutePercentageError_nonneg {Nb : ℕ} (hNb : 0 < Nb)
    (binv biri : Fin Nb → ℝ) (hIri : ∀ i, 0 < biri i) :
    0 ≤ meanAbsolutePercentageError binv biri := by
  have hN : (0 : ℝ) < Nb := by exact_mod_cast hNb
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hIri i).le

/-- On positive denominators, the absolute mean signed percentage is bounded by
Eq. (3.4).  This proof preserves the numerator-only absolute value. -/
theorem abs_meanSignedPercentageError_le {Nb : ℕ} (hNb : 0 < Nb)
    (binv biri : Fin Nb → ℝ) (hIri : ∀ i, 0 < biri i) :
    |meanSignedPercentageError binv biri| ≤ meanAbsolutePercentageError binv biri := by
  have hN : (0 : ℝ) < Nb := by exact_mod_cast hNb
  unfold meanSignedPercentageError meanAbsolutePercentageError
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 100 / (Nb : ℝ) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 100 / (Nb : ℝ) by positivity)
  calc
    |∑ i, signedError binv biri i / biri i| ≤
        ∑ i, |signedError binv biri i / biri i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |signedError binv biri i| / biri i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_div, abs_of_pos (hIri i)]

/-- The article's printed number of paired vertical-TEC values. -/
def printedNb : ℕ := 750

/-- The article's printed latitude-cell count in the grid statement. -/
def printedLatitudeCells : ℕ := 30

/-- The article's printed longitude-cell count in the grid statement. -/
def printedLongitudeCells : ℕ := 12

/-- The source inconsistency is preserved: `30 × 12 = 360`, not `750`. -/
theorem printed_grid_count_inconsistency :
    printedNb ≠ printedLatitudeCells * printedLongitudeCells := by
  norm_num [printedNb, printedLatitudeCells, printedLongitudeCells]

end GeoLean.Geophysics.MitchellSpencer2003Tomography
