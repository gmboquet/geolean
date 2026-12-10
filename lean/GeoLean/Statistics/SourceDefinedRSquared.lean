import Mathlib

/-!
# The source-defined bounded R-squared ratio

This module formalizes only Eq. (6) of Chen, *Modeling of Experimental
Adsorption Isotherm Data* (physical page 5, printed page 18). The source uses
`q_m` inside both sums even though the same symbol elsewhere denotes a
Langmuir capacity parameter. We therefore use observed values `y`, pointwise
predictions `yhat`, and the observed mean explicitly.

No fitting procedure, Pearson-correlation identity, statistical significance,
or physical mechanism is asserted.
-/

namespace GeoLean.Statistics.SourceDefinedRSquared

open scoped BigOperators

variable {Index : Type*} [Fintype Index]

/-- The arithmetic mean of the observed values on a finite index type. -/
noncomputable def observedMean (y : Index → ℝ) : ℝ :=
  (∑ i, y i) / (Fintype.card Index : ℝ)

/-- The printed numerator, with pointwise predictions replacing the source's
overloaded model-value notation. -/
noncomputable def regressionSum (yhat : Index → ℝ) (ybar : ℝ) : ℝ :=
  ∑ i, (yhat i - ybar) ^ 2

/-- The printed residual sum, using prediction minus observation as printed. -/
noncomputable def residualSum (y yhat : Index → ℝ) : ℝ :=
  ∑ i, (yhat i - y i) ^ 2

/-- The total denominator of the printed ratio. -/
noncomputable def denominator (y yhat : Index → ℝ) (ybar : ℝ) : ℝ :=
  regressionSum yhat ybar + residualSum y yhat

/-- Eq. (6), with the observed mean made explicit. -/
noncomputable def rSquared (y yhat : Index → ℝ) : ℝ :=
  regressionSum yhat (observedMean y) / denominator y yhat (observedMean y)

theorem regressionSum_nonneg (yhat : Index → ℝ) (ybar : ℝ) :
    0 ≤ regressionSum yhat ybar := by
  unfold regressionSum
  exact Finset.sum_nonneg fun i _ => sq_nonneg (yhat i - ybar)

theorem residualSum_nonneg (y yhat : Index → ℝ) :
    0 ≤ residualSum y yhat := by
  unfold residualSum
  exact Finset.sum_nonneg fun i _ => sq_nonneg (yhat i - y i)

theorem denominator_nonneg (y yhat : Index → ℝ) (ybar : ℝ) :
    0 ≤ denominator y yhat ybar := by
  exact add_nonneg (regressionSum_nonneg yhat ybar) (residualSum_nonneg y yhat)

/-- Nonzero denominator and nonnegativity of the two sums give the lower
bound. Since the denominator is the sum of two nonnegative quantities, its
nonzero premise is equivalent here to positivity. -/
theorem rSquared_nonneg (y yhat : Index → ℝ)
    (hden : denominator y yhat (observedMean y) ≠ 0) :
    0 ≤ rSquared y yhat := by
  have hpos : 0 < denominator y yhat (observedMean y) :=
    lt_of_le_of_ne (denominator_nonneg y yhat (observedMean y)) (Ne.symm hden)
  exact div_nonneg (regressionSum_nonneg yhat (observedMean y)) hpos.le

/-- The numerator cannot exceed the sum of the numerator and the nonnegative
residual sum. -/
theorem rSquared_le_one (y yhat : Index → ℝ)
    (hden : denominator y yhat (observedMean y) ≠ 0) :
    rSquared y yhat ≤ 1 := by
  have hpos : 0 < denominator y yhat (observedMean y) :=
    lt_of_le_of_ne (denominator_nonneg y yhat (observedMean y)) (Ne.symm hden)
  unfold rSquared
  apply (div_le_one hpos).2
  exact le_add_of_nonneg_right (residualSum_nonneg y yhat)

/-- The complete elementary boundedness result for the source-defined ratio. -/
theorem rSquared_bounds (y yhat : Index → ℝ)
    (hden : denominator y yhat (observedMean y) ≠ 0) :
    0 ≤ rSquared y yhat ∧ rSquared y yhat ≤ 1 := by
  exact ⟨rSquared_nonneg y yhat hden, rSquared_le_one y yhat hden⟩

/-- Perfect pointwise prediction makes the printed residual sum vanish. -/
theorem residualSum_eq_zero_of_perfectPrediction (y yhat : Index → ℝ)
    (hperfect : ∀ i, yhat i = y i) :
    residualSum y yhat = 0 := by
  unfold residualSum
  apply Finset.sum_eq_zero
  intro i _
  simp [hperfect i]

/-- With positive observed regression variation, perfect prediction gives the
source-defined ratio one. -/
theorem rSquared_eq_one_of_perfectPrediction (y yhat : Index → ℝ)
    (hperfect : ∀ i, yhat i = y i)
    (hreg : 0 < regressionSum y (observedMean y)) :
    rSquared y yhat = 1 := by
  have hres : residualSum y yhat = 0 :=
    residualSum_eq_zero_of_perfectPrediction y yhat hperfect
  have hreg' : 0 < regressionSum yhat (observedMean y) := by
    simpa only [regressionSum, hperfect] using hreg
  unfold rSquared denominator
  rw [hres, add_zero]
  exact div_self (ne_of_gt hreg')

#print axioms observedMean
#print axioms regressionSum
#print axioms residualSum
#print axioms denominator
#print axioms rSquared
#print axioms regressionSum_nonneg
#print axioms residualSum_nonneg
#print axioms denominator_nonneg
#print axioms rSquared_nonneg
#print axioms rSquared_le_one
#print axioms rSquared_bounds
#print axioms residualSum_eq_zero_of_perfectPrediction
#print axioms rSquared_eq_one_of_perfectPrediction

end GeoLean.Statistics.SourceDefinedRSquared
