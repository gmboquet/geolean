import Mathlib.Tactic

/-!
# Displayed adsorption-capacity comparisons

Xunjun Chen, *Modeling of Experimental Adsorption Isotherm Data*, Information
6 (2015), 14–22, DOI `10.3390/info6010014`; original PDF SHA-256
`20585ef389e2ad0978cb66d6b98058d6fc30045374a551642adff6a805457411`.
The sources are Table 1 on physical page 3 (printed page 16), image SHA-256
`17e619a7d4f9704d6f58864b42925aa6721222ec469d6babb1dc870937fb4030`,
and Table 5 on physical page 7 (printed page 20), image SHA-256
`62d75d1c0836b18efbf6255b3423ad790b2ae4a0d77348119a053ebe76baecad`.

All numbers below are the displayed decimals, represented exactly as rational
numbers in mg P/g. For each material, the checked experimental capacity is its
largest displayed Table 1 `q_e`: M1 5.01, M2 20.91, M3 44.30, and M4 52.14.
The eight absolute differences from the displayed linear and nonlinear
Langmuir `q_m` values equal the eight displayed Table 5 `D^a` entries.

This is only the arithmetic correspondence observed between the two tables.
The article's prose does not give a precise general formula for `D^a`, and no
such definition is introduced here. These theorems do not replay either fit,
reconstruct unrounded measurements, or certify the complete paper. Ordering
claims concern only the displayed six-row datasets, not unrounded observations.
-/

namespace GeoLean.Dynamics.AdsorptionCapacityComparisons

/-- All eight displayed Table 5 differences, using exact displayed rationals. -/
theorem table5_displayed_capacity_differences :
    |(592 : ℚ) / 100 - 501 / 100| = 91 / 100 ∧
    |(629 : ℚ) / 100 - 501 / 100| = 128 / 100 ∧
    |(2082 : ℚ) / 100 - 2091 / 100| = 9 / 100 ∧
    |(2118 : ℚ) / 100 - 2091 / 100| = 27 / 100 ∧
    |(4436 : ℚ) / 100 - 4430 / 100| = 6 / 100 ∧
    |(4517 : ℚ) / 100 - 4430 / 100| = 87 / 100 ∧
    |(5253 : ℚ) / 100 - 5214 / 100| = 39 / 100 ∧
    |(5423 : ℚ) / 100 - 5214 / 100| = 209 / 100 := by
  norm_num

/-- M1 nonlinear Langmuir: `|5.92 - 5.01| = 0.91`. -/
theorem m1_nonlinear_displayed_difference :
    |(592 : ℚ) / 100 - 501 / 100| = 91 / 100 := by
  norm_num

/-- M1 linear Langmuir: `|6.29 - 5.01| = 1.28`. -/
theorem m1_linear_displayed_difference :
    |(629 : ℚ) / 100 - 501 / 100| = 128 / 100 := by
  norm_num

/-- M2 nonlinear Langmuir: `|20.82 - 20.91| = 0.09`. -/
theorem m2_nonlinear_displayed_difference :
    |(2082 : ℚ) / 100 - 2091 / 100| = 9 / 100 := by
  norm_num

/-- M2 linear Langmuir: `|21.18 - 20.91| = 0.27`. -/
theorem m2_linear_displayed_difference :
    |(2118 : ℚ) / 100 - 2091 / 100| = 27 / 100 := by
  norm_num

/-- M3 nonlinear Langmuir: `|44.36 - 44.30| = 0.06`. -/
theorem m3_nonlinear_displayed_difference :
    |(4436 : ℚ) / 100 - 4430 / 100| = 6 / 100 := by
  norm_num

/-- M3 linear Langmuir: `|45.17 - 44.30| = 0.87`. -/
theorem m3_linear_displayed_difference :
    |(4517 : ℚ) / 100 - 4430 / 100| = 87 / 100 := by
  norm_num

/-- M4 nonlinear Langmuir: `|52.53 - 52.14| = 0.39`. -/
theorem m4_nonlinear_displayed_difference :
    |(5253 : ℚ) / 100 - 5214 / 100| = 39 / 100 := by
  norm_num

/-- M4 linear Langmuir: `|54.23 - 52.14| = 2.09`. -/
theorem m4_linear_displayed_difference :
    |(5423 : ℚ) / 100 - 5214 / 100| = 209 / 100 := by
  norm_num

/-- M1's displayed 5.01 is at least every displayed `q_e` in its six rows. -/
theorem m1_largest_displayed_qe :
    (501 : ℚ) / 100 ≥ 21 / 1000 ∧
    (501 : ℚ) / 100 ≥ 39 / 100 ∧
    (501 : ℚ) / 100 ≥ 191 / 100 ∧
    (501 : ℚ) / 100 ≥ 388 / 100 ∧
    (501 : ℚ) / 100 ≥ 482 / 100 ∧
    (501 : ℚ) / 100 ≥ 501 / 100 := by
  norm_num

/-- M2's displayed 20.91 is at least every displayed `q_e` in its six rows. -/
theorem m2_largest_displayed_qe :
    (2091 : ℚ) / 100 ≥ 93 / 100 ∧
    (2091 : ℚ) / 100 ≥ 191 / 100 ∧
    (2091 : ℚ) / 100 ≥ 856 / 100 ∧
    (2091 : ℚ) / 100 ≥ 1718 / 100 ∧
    (2091 : ℚ) / 100 ≥ 1974 / 100 ∧
    (2091 : ℚ) / 100 ≥ 2091 / 100 := by
  norm_num

/-- M3's displayed 44.30 is at least every displayed `q_e` in its six rows. -/
theorem m3_largest_displayed_qe :
    (4430 : ℚ) / 100 ≥ 98 / 100 ∧
    (4430 : ℚ) / 100 ≥ 192 / 100 ∧
    (4430 : ℚ) / 100 ≥ 926 / 100 ∧
    (4430 : ℚ) / 100 ≥ 1949 / 100 ∧
    (4430 : ℚ) / 100 ≥ 4222 / 100 ∧
    (4430 : ℚ) / 100 ≥ 4430 / 100 := by
  norm_num

/-- M4's displayed 52.14 is at least every displayed `q_e` in its six rows. -/
theorem m4_largest_displayed_qe :
    (5214 : ℚ) / 100 ≥ 95 / 100 ∧
    (5214 : ℚ) / 100 ≥ 194 / 100 ∧
    (5214 : ℚ) / 100 ≥ 926 / 100 ∧
    (5214 : ℚ) / 100 ≥ 1897 / 100 ∧
    (5214 : ℚ) / 100 ≥ 4495 / 100 ∧
    (5214 : ℚ) / 100 ≥ 5214 / 100 := by
  norm_num

#print axioms table5_displayed_capacity_differences
#print axioms m1_nonlinear_displayed_difference
#print axioms m1_linear_displayed_difference
#print axioms m2_nonlinear_displayed_difference
#print axioms m2_linear_displayed_difference
#print axioms m3_nonlinear_displayed_difference
#print axioms m3_linear_displayed_difference
#print axioms m4_nonlinear_displayed_difference
#print axioms m4_linear_displayed_difference
#print axioms m1_largest_displayed_qe
#print axioms m2_largest_displayed_qe
#print axioms m3_largest_displayed_qe
#print axioms m4_largest_displayed_qe

end GeoLean.Dynamics.AdsorptionCapacityComparisons
