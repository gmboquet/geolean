import Mathlib

/-!
Finite-prefix rejection for a claimed discrete probability mass law.
If two nonnegative mass entries already exceed one, no remaining
nonnegative entries can make the law normalized. The CSEP paper
Equation 2 supplies a concrete scientific fixture below; source-version
identity and the printed formula are bound separately in the corpus.
-/

namespace GeoLean.Statistics.FiniteMassRejection

/-- The two first terms of the printed CSEP negative-binomial expression
at shape `τ = 2`. The gamma coefficient is `ω + 1` in this case. -/
def printedShapeTwoMass (nu : ℚ) (omega : ℕ) : ℚ :=
  (omega + 1 : ℚ) * nu ^ omega * (1 - nu) ^ omega

theorem printedShapeTwo_first_two_exceed_one
    (nu : ℚ) (hnu : 0 < nu) (hnu1 : nu < 1) :
    1 < printedShapeTwoMass nu 0 + printedShapeTwoMass nu 1 := by
  have hproduct : 0 < nu * (1 - nu) := mul_pos hnu (sub_pos.mpr hnu1)
  have hzero : printedShapeTwoMass nu 0 = 1 := by
    simp [printedShapeTwoMass]
  have hone : printedShapeTwoMass nu 1 = 2 * nu * (1 - nu) := by
    norm_num [printedShapeTwoMass]
  rw [hzero, hone]
  nlinarith

/-- A normalized nonnegative discrete law cannot have a finite prefix
whose mass exceeds one. The premise records the necessary prefix bound. -/
theorem printedShapeTwo_reject_normalized
    (nu : ℚ) (hnu : 0 < nu) (hnu1 : nu < 1)
    (prefixBound : printedShapeTwoMass nu 0 + printedShapeTwoMass nu 1 ≤ 1) :
    False := by
  have excess := printedShapeTwo_first_two_exceed_one nu hnu hnu1
  exact (not_lt_of_ge prefixBound excess)

theorem csep_quarter_first_two_exceed_one :
    1 < printedShapeTwoMass (1 / 4) 0 + printedShapeTwoMass (1 / 4) 1 := by
  exact printedShapeTwo_first_two_exceed_one (1 / 4) (by norm_num) (by norm_num)

theorem csep_quarter_printed_variance_conflict :
    ((1 - (1 / 4 : ℚ)) / (1 / 4 : ℚ) ^ 2) = 12 ∧
    ((2 : ℚ) * (1 - (1 / 4 : ℚ)) / (1 / 4 : ℚ) ^ 2) = 24 := by
  constructor <;> norm_num

end GeoLean.Statistics.FiniteMassRejection
