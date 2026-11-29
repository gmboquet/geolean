import GeoLean.Validation.QuantitativeValidationSource
import Mathlib.Probability.Moments.Covariance

/-! The paired horizontal registration contrast on the same joint law. -/
namespace GeoLean.RiverFormation.R03.RegistrationCovariance

open GeoLean.Validation
open GeoLean.Validation.QuantitativeValidationSource (CheckedCovariance checkCovarianceFactors matrixEntry quadraticForm)
open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

structure Joint where
  matrix : List (List ℚ)
  size : matrix.length = 4
  symmetric : ∀ i j : Fin 4, matrixEntry matrix i.val j.val = matrixEntry matrix j.val i.val
  checked : CheckedCovariance matrix

def Joint.entry (joint : Joint) (i j : Fin 4) : ℚ := matrixEntry joint.matrix i.val j.val

/-- Generate the same rational LDLᵀ factors and verify every original entry. -/
def checkJoint (matrix : List (List ℚ)) : Option Joint :=
  if size : matrix.length = 4 then
    if symmetric : ∀ i j : Fin 4, matrixEntry matrix i.val j.val = matrixEntry matrix j.val i.val then do
      let factors ← CovarianceFactorReplay.eliminate 4 matrix
      let checked ← checkCovarianceFactors matrix factors
      return ⟨matrix, size, symmetric, checked⟩
    else none
  else none

private theorem positiveForm (matrix : List (List ℚ)) {n : ℕ} (size : matrix.length = n)
    (checked : CheckedCovariance matrix) (coefficients : Fin n → ℝ) :
    0 ≤ quadraticForm (fun i j => matrixEntry matrix i.val j.val) coefficients := by
  subst n
  exact checked.math_meaning.1 coefficients

theorem Joint.nonnegative (joint : Joint) (coefficients : Fin 4 → ℝ) : 0 ≤ quadraticForm joint.entry coefficients :=
  positiveForm joint.matrix joint.size joint.checked coefficients

def before (axis : Fin 2) : Fin 4 := Fin.castAdd 2 axis
def after (axis : Fin 2) : Fin 4 := Fin.natAdd 2 axis

def Joint.contrast (joint : Joint) (i j : Fin 2) : ℚ :=
  joint.entry (after i) (after j) + joint.entry (before i) (before j) -
    joint.entry (after i) (before j) - joint.entry (before i) (after j)

def Joint.contrastRows (joint : Joint) : List (List ℚ) :=
  List.ofFn (fun i : Fin 2 => List.ofFn (joint.contrast i))

theorem Joint.contrastRows_entry (joint : Joint) (i j : Fin 2) :
    matrixEntry joint.contrastRows i.val j.val = joint.contrast i j := by
  simp only [Joint.contrastRows, matrixEntry, CovarianceFactorReplay.entry, List.getElem?_ofFn,
    Fin.isLt, dite_true, Option.getD_some, Fin.eta]

theorem Joint.contrast_symmetric (joint : Joint) (i j : Fin 2) : joint.contrast i j = joint.contrast j i := by
  have symmetric (x y : Fin 4) : joint.entry x y = joint.entry y x := joint.symmetric x y
  unfold Joint.contrast
  rw [symmetric (after i) (after j), symmetric (before i) (before j),
    symmetric (after i) (before j), symmetric (before i) (after j)]
  ring

theorem Joint.contrast_nonnegative (joint : Joint) (coefficients : Fin 2 → ℝ) :
    0 ≤ quadraticForm joint.contrast coefficients := by
  let signed : Fin (2 + 2) → ℝ := Fin.addCases (fun i => -coefficients i) coefficients
  have same : quadraticForm joint.contrast coefficients = quadraticForm joint.entry signed := by
    simp only [quadraticForm, Fin.sum_univ_add (a := 2) (b := 2), signed,
      Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two, Joint.contrast, before, after, Rat.cast_add, Rat.cast_sub]
    ring
  rw [same]
  exact joint.nonnegative signed

/-- Each reported entry is the covariance of the actual after-minus-before errors on a realizing joint law. -/
theorem Joint.contrast_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (joint : Joint) (errors : Fin 4 → Ω → ℝ) (integrable : ∀ coordinate, MemLp (errors coordinate) 2 μ)
    (realizes : ∀ i j, cov[errors i, errors j; μ] = (joint.entry i j : ℝ)) (i j : Fin 2) :
    cov[errors (after i) - errors (before i), errors (after j) - errors (before j); μ] = (joint.contrast i j : ℝ) := by
  rw [covariance_sub_left (integrable _) (integrable _) ((integrable _).sub (integrable _)),
    covariance_sub_right (integrable _) (integrable _) (integrable _),
    covariance_sub_right (integrable _) (integrable _) (integrable _)]
  simp only [realizes, Joint.contrast, Rat.cast_add, Rat.cast_sub]
  ring

end GeoLean.RiverFormation.R03.RegistrationCovariance
