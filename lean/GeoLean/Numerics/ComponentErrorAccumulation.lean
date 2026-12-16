import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# Componentwise transition and observation error bounds

Each coordinate represents a checked norm on one block of the same model and
branch. Nonnegative transition gains transport component radii. A structural
zero removes a dependency even when its input error has no certified radius.
These statements assume the transition and observation inequalities for the
actual model, coordinates, and support.
-/

namespace GeoLean.Numerics.ComponentErrorAccumulation

open scoped BigOperators

/-- Only nonzero dependencies need independent input radii. -/
theorem weighted_error_bound {Index : Type*} [Fintype Index]
    (gain error bound : Index → ℝ)
    (nonnegative : ∀ i, 0 ≤ gain i)
    (known : ∀ i, gain i ≠ 0 → error i ≤ bound i) :
    (∑ i, gain i * error i) ≤ ∑ i, gain i * bound i := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases zero : gain i = 0
  · simp [zero]
  · exact mul_le_mul_of_nonneg_left (known i zero) (nonnegative i)

/-- A row of the next state radius needs bounds only on its own dependencies. -/
theorem transition_row_bound {Index : Type*} [Fintype Index]
    (gain error bound : Index → ℝ) (nextError actualDefect defectBound : ℝ)
    (nonnegative : ∀ i, 0 ≤ gain i)
    (known : ∀ i, gain i ≠ 0 → error i ≤ bound i)
    (estimate : nextError ≤ (∑ i, gain i * error i) + actualDefect)
    (defect : actualDefect ≤ defectBound) :
    nextError ≤ (∑ i, gain i * bound i) + defectBound :=
  estimate.trans (add_le_add (weighted_error_bound gain error bound nonnegative known) defect)

/-- Contiguous transitions can compose time-varying component gains. -/
theorem accumulate_error {Block : Type*} [Fintype Block]
    (error radius defect : ℕ → Block → ℝ)
    (gain : ℕ → Block → Block → ℝ)
    (nonnegative : ∀ n i j, 0 ≤ gain n i j)
    (initial : ∀ i, error 0 i ≤ radius 0 i)
    (transition : ∀ n i,
      error (n + 1) i ≤ (∑ j, gain n i j * error n j) + defect n i)
    (recurrence : ∀ n i,
      radius (n + 1) i = (∑ j, gain n i j * radius n j) + defect n i) :
    ∀ n i, error n i ≤ radius n i := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih =>
      intro i
      rw [recurrence n i]
      exact transition_row_bound (gain n i) (error n) (radius n)
        (error (n + 1) i) (defect n i) (defect n i) (nonnegative n i)
        (fun j _ => ih j) (transition n i) le_rfl

/-- A row can have a certified radius even after an earlier radius was absent.
Its certificate needs known incoming radii only on nonzero dependencies. -/
theorem accumulate_known_error {Block : Type*} [Fintype Block]
    (error defect certifiedDefect : ℕ → Block → ℝ)
    (radius : ℕ → Block → Option ℝ)
    (gain : ℕ → Block → Block → ℝ)
    (nonnegative : ∀ n i j, 0 ≤ gain n i j)
    (initial : ∀ i r, radius 0 i = some r → error 0 i ≤ r)
    (transition : ∀ n i,
      error (n + 1) i ≤ (∑ j, gain n i j * error n j) + defect n i)
    (certificates : ∀ n i r, radius (n + 1) i = some r →
      ∃ incoming : Block → ℝ,
        (∀ j, gain n i j ≠ 0 → radius n j = some (incoming j)) ∧
        defect n i ≤ certifiedDefect n i ∧
        (∑ j, gain n i j * incoming j) + certifiedDefect n i ≤ r) :
    ∀ n i r, radius n i = some r → error n i ≤ r := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih =>
      intro i r present
      obtain ⟨incoming, known, defectProof, computed⟩ := certificates n i r present
      exact (transition_row_bound (gain n i) (error n) incoming
        (error (n + 1) i) (defect n i) (certifiedDefect n i) (nonnegative n i)
        (fun j nonzero => ih j (incoming j) (known j nonzero)) (transition n i)
        defectProof).trans computed

/-- An observation may depend only on selected coordinates at selected times.
Use `Index = Time × Block` for a weighted state history. The support allowance
must already bound any interpolation or reconstruction term. -/
theorem observation_bound {Index : Type*} [Fintype Index]
    (weight error radius : Index → ℝ) (observedError supportAllowance : ℝ)
    (known : ∀ i, |weight i| ≠ 0 → error i ≤ radius i)
    (observation : observedError ≤ (∑ i, |weight i| * error i) + supportAllowance) :
    observedError ≤ (∑ i, |weight i| * radius i) + supportAllowance :=
  observation.trans (add_le_add_right
    (weighted_error_bound (fun i => |weight i|) error radius
      (fun i => abs_nonneg (weight i)) known) supportAllowance)


/-- Signed propagation can tighten a storage error using an independent bound
at exactly the same endpoint. The additive balance is an explicit premise. -/
theorem additive_error_intersection
    (opening increment closing openingLower openingUpper incrementLower incrementUpper
      endpointLower endpointUpper : ℝ)
    (balance : closing = opening + increment)
    (initial : openingLower ≤ opening ∧ opening ≤ openingUpper)
    (defect : incrementLower ≤ increment ∧ increment ≤ incrementUpper)
    (endpoint : endpointLower ≤ closing ∧ closing ≤ endpointUpper) :
    max (openingLower + incrementLower) endpointLower ≤ closing ∧
      closing ≤ min (openingUpper + incrementUpper) endpointUpper := by
  have lower : openingLower + incrementLower ≤ closing := by
    rw [balance]
    exact add_le_add initial.1 defect.1
  have upper : closing ≤ openingUpper + incrementUpper := by
    rw [balance]
    exact add_le_add initial.2 defect.2
  exact ⟨max_le lower endpoint.1, le_min upper endpoint.2⟩

end GeoLean.Numerics.ComponentErrorAccumulation
