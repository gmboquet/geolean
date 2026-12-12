import GeoLean.Numerics.FiniteFourier2D

/-!
# Karinen–Mursula (2005): bounded Fourier transcription

Source: OA-GEO-W2153985013, physical PDF page 4 (printed page 478),
Section 3.2, Eqs. (1)–(2) and the following coefficient-count paragraph.
The normalized review used here has SHA-256
`399e4423197580826a31183212ac989cd26262ac4f73762d0a83c82338616082`.

The source prints no transform normalization.  `printedCoefficient` therefore
has no inserted factor.  The full-grid inverse theorems below explicitly use a
separately declared normalized inverse; they are not assertions that the
printed 7-by-7 truncation is an exact inverse.
-/

namespace GeoLean.Geophysics.KarinenMursula2005Fourier

open scoped BigOperators
open ZMod
open GeoLean.Numerics.FiniteFourier2D

noncomputable section

/-- Negative complex exponential in Eq. (2), using least residues for the
finite cyclic indices. -/
def backwardPhase {N : ℕ} [NeZero N] (s m : ZMod N) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (s.val * m.val : ℕ) / (N : ℂ)))

/-- Positive complex exponential in Eq. (1). -/
def forwardPhase {N : ℕ} [NeZero N] (s m : ZMod N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s.val * m.val : ℕ) / (N : ℂ))

/-- Eq. (2): the full finite, unnormalized coefficient sum.  The two factors
remain separate, as printed; no `1 / (N₁*N₂)` factor is inserted. -/
def printedCoefficient {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (Sq : ZMod N₁ → ZMod N₂ → ℂ) (m : ZMod N₁) (n : ZMod N₂) : ℂ :=
  ∑ s : ZMod N₁, ∑ t : ZMod N₂,
    Sq s t * backwardPhase s m * backwardPhase t n

/-- Full-grid positive-exponential sum, introduced only for normalization
accounting.  This is not the printed truncated Eq. (1). -/
def fullPositiveSum {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (A : ZMod N₁ → ZMod N₂ → ℂ) (s : ZMod N₁) (t : ZMod N₂) : ℂ :=
  ∑ m : ZMod N₁, ∑ n : ZMod N₂,
    A m n * forwardPhase s m * forwardPhase t n

/-- Literal natural-number transcription of Eq. (1), including its inclusive
upper bounds.  `range (N₁ - 6 + 1)` is exactly `m = 0, ..., N₁ - 6`;
similarly for `n`.  There is deliberately no inverse-normalization factor. -/
def printedTruncatedReconstruction (N₁ N₂ : ℕ) (A : ℕ → ℕ → ℂ) (s t : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (N₁ - 6 + 1), ∑ n ∈ Finset.range (N₂ - 18 + 1),
    A m n *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s * m : ℕ) / (N₁ : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t * n : ℕ) / (N₂ : ℂ))

private theorem stdAddChar_neg_mul (N : ℕ) [NeZero N] (s m : ZMod N) :
    stdAddChar (-(s * m)) = backwardPhase s m := by
  have hsm : -(s * m) = ((-(s.val * m.val) : ℤ) : ZMod N) := by
    push_cast
    simp
  rw [hsm, ZMod.stdAddChar_coe, backwardPhase]
  push_cast
  ring_nf

private theorem stdAddChar_pos_mul (N : ℕ) [NeZero N] (s m : ZMod N) :
    stdAddChar (s * m) = forwardPhase s m := by
  have hsm : s * m = (((s.val * m.val : ℕ) : ℤ) : ZMod N) := by
    push_cast
    simp
  rw [hsm, ZMod.stdAddChar_coe, forwardPhase]
  push_cast
  ring_nf

/-- The exact exponential transcription of Eq. (2) is the reusable
unnormalized forward transform, up to the formally immaterial sum order. -/
theorem printedCoefficient_eq_unnormalizedForward
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (Sq : ZMod N₁ → ZMod N₂ → ℂ) (m : ZMod N₁) (n : ZMod N₂) :
    printedCoefficient Sq m n = unnormalizedForward Sq m n := by
  rw [unnormalizedForward, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [stdAddChar_neg_mul, stdAddChar_neg_mul]
  ring

/-- The positive-exponential full sum is the reusable unnormalized inverse. -/
theorem fullPositiveSum_eq_unnormalizedInverse
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (A : ZMod N₁ → ZMod N₂ → ℂ) (s : ZMod N₁) (t : ZMod N₂) :
    fullPositiveSum A s t = unnormalizedInverse A s t := by
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  rw [stdAddChar_pos_mul, stdAddChar_pos_mul]
  ring

/-- Conditional full-grid inversion of Eq. (2).  The inverse on the left is
explicitly normalized and uses every mode; this does not assert exactness of
Eq. (1)'s truncation. -/
theorem normalized_full_inverse_of_printedCoefficient
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (Sq : ZMod N₁ → ZMod N₂ → ℂ) :
    normalizedInverse (printedCoefficient Sq) = Sq := by
  have hc : printedCoefficient Sq = unnormalizedForward Sq := by
    funext m n
    exact printedCoefficient_eq_unnormalizedForward Sq m n
  rw [hc]
  exact normalizedInverse_forward Sq

/-- With no inverse factor, a full-grid composition of the printed forward
convention has scale `N₁*N₂`. -/
theorem fullPositiveSum_printedCoefficient
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (Sq : ZMod N₁ → ZMod N₂ → ℂ) (s : ZMod N₁) (t : ZMod N₂) :
    fullPositiveSum (printedCoefficient Sq) s t = (N₁ * N₂ : ℕ) * Sq s t := by
  have hc : printedCoefficient Sq = unnormalizedForward Sq := by
    funext m n
    exact printedCoefficient_eq_unnormalizedForward Sq m n
  rw [fullPositiveSum_eq_unnormalizedInverse, hc]
  exact unnormalizedInverse_forward Sq s t

/-- Source specialization: the unnormalized full-grid scale is exactly 288.
The printed Eq. (1) is truncated and is not covered by this full-grid law. -/
theorem fullPositiveSum_printedCoefficient_12_24
    (Sq : ZMod 12 → ZMod 24 → ℂ) (s : ZMod 12) (t : ZMod 24) :
    fullPositiveSum (printedCoefficient Sq) s t = (288 : ℂ) * Sq s t := by
  simpa using fullPositiveSum_printedCoefficient Sq s t

/-- The inclusive mode pairs printed for `N₁ = 12`, `N₂ = 24`. -/
def printedModePairs : Finset (ℕ × ℕ) :=
  Finset.range (12 - 6 + 1) ×ˢ Finset.range (24 - 18 + 1)

/-- The DC pair is retained in the literal mode set. -/
def dcPair : ℕ × ℕ := (0, 0)

/-- Non-DC printed mode pairs; removing DC must not be confused with changing
an inclusive source bound. -/
def nonDCModePairs : Finset (ℕ × ℕ) := printedModePairs.erase dcPair

theorem mem_printedModePairs_iff (p : ℕ × ℕ) :
    p ∈ printedModePairs ↔ p.1 ≤ 6 ∧ p.2 ≤ 6 := by
  simp [printedModePairs]
  omega

theorem dcPair_mem_printedModePairs : dcPair ∈ printedModePairs := by
  norm_num [dcPair, printedModePairs]

theorem mem_nonDCModePairs_iff (p : ℕ × ℕ) :
    p ∈ nonDCModePairs ↔ p ∈ printedModePairs ∧ p ≠ dcPair := by
  simp [nonDCModePairs, and_comm]

/-- Inclusive bounds give 49 pairs including DC. -/
theorem printedModePairs_card : printedModePairs.card = 49 := by
  norm_num [printedModePairs, Finset.card_product]

/-- The same literal bounds give 48 pairs other than DC, reconciling the
following paragraph's “48 Fourier coefficients” wording without deleting DC. -/
theorem nonDCModePairs_card : nonDCModePairs.card = 48 := by
  rw [nonDCModePairs, Finset.card_erase_of_mem dcPair_mem_printedModePairs,
    printedModePairs_card]

/-- The full source grid has 288 month/hour entries, so the 49-term printed
truncation is strictly smaller as an index set. -/
theorem fullGrid_card : (Finset.range 12 ×ˢ Finset.range 24).card = 288 := by
  norm_num [Finset.card_product]

end

end GeoLean.Geophysics.KarinenMursula2005Fourier
