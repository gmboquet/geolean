import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Fixed-loading derivative for the dual-site Langmuir model

This module independently formalizes the bounded calculus route in Hu et al.
(2023), DOI `10.1007/s40789-023-00629-x`, Eqs. (5)--(7) and (17)--(22).
The coverage weights are `1 - alpha` and `alpha`, and the Arrhenius closure is
`K_i(T) = A_i * exp (-E_i / (R*T))`.

For differentiable pressure and site-constant paths, fixed coverage gives

`theta_P * P_T + theta_K1 * K1_T + theta_K2 * K2_T = 0`.

Thus, when `theta_P` is nonzero, `P_T = -theta_T / theta_P`.  Substituting the
Arrhenius derivatives proves the printed Eq. (22): its numerator is the sum of
site-wise products, with factors `-K_i*E_i/(R*T^2)`.  The printed Eq. (21),
which instead has a positive product-of-sums numerator, is not this derivative.
An exact rational counterexample below also shows that negating Eq. (21) does
not repair its product-of-sums error.  Consequently the source's correct and
incorrect labels for Eqs. (21) and (22) are reversed.

The results are algebraic and analytic identities under explicit hypotheses.
They do not assert a numerical fit replay, a universal adsorption law, or a
whole-paper certificate.
-/

namespace GeoLean.Dynamics.DualSiteIsostericDerivative

/-- One weighted Langmuir site contribution. -/
noncomputable def siteCoverage (weight K P : ℝ) : ℝ :=
  weight * K * P / (1 + K * P)

/-- Dual-site coverage with weights `1 - alpha` and `alpha`. -/
noncomputable def coverage (alpha K1 K2 P : ℝ) : ℝ :=
  siteCoverage (1 - alpha) K1 P + siteCoverage alpha K2 P

/-- Partial derivative of one site contribution with respect to pressure. -/
noncomputable def siteCoveragePressurePartial (weight K P : ℝ) : ℝ :=
  weight * K / (1 + K * P) ^ 2

/-- Partial derivative of the first site contribution with respect to `K1`. -/
noncomputable def coverageK1Partial (alpha K1 P : ℝ) : ℝ :=
  (1 - alpha) * P / (1 + K1 * P) ^ 2

/-- Partial derivative of the second site contribution with respect to `K2`. -/
noncomputable def coverageK2Partial (alpha K2 P : ℝ) : ℝ :=
  alpha * P / (1 + K2 * P) ^ 2

/-- Partial derivative `theta_P` at fixed site constants. -/
noncomputable def coveragePressurePartial (alpha K1 K2 P : ℝ) : ℝ :=
  siteCoveragePressurePartial (1 - alpha) K1 P +
    siteCoveragePressurePartial alpha K2 P

/-- The source's Arrhenius closure for either site constant. -/
noncomputable def arrhenius (A E R T : ℝ) : ℝ :=
  A * Real.exp (-E / (R * T))

/-- Positive temperature derivative of the Arrhenius closure. -/
noncomputable def arrheniusTemperaturePartial (K E R T : ℝ) : ℝ :=
  K * E / (R * T ^ 2)

/-- Numerator of printed Eq. (21): a positive product of two sums. -/
noncomputable def printedEq21Numerator (alpha K1 K2 E1 E2 R T P : ℝ) : ℝ :=
  (coverageK1Partial alpha K1 P + coverageK2Partial alpha K2 P) *
    ((K1 * E1 + K2 * E2) / (R * T ^ 2))

/-- Numerator of printed Eq. (22): the sum of signed site-wise products. -/
noncomputable def printedEq22Numerator (alpha K1 K2 E1 E2 R T P : ℝ) : ℝ :=
  coverageK1Partial alpha K1 P * (-K1 * E1 / (R * T ^ 2)) +
    coverageK2Partial alpha K2 P * (-K2 * E2 / (R * T ^ 2))

/-- Printed Eq. (21), retained here as a formula rather than a valid identity. -/
noncomputable def printedEq21 (alpha K1 K2 E1 E2 R T P : ℝ) : ℝ :=
  printedEq21Numerator alpha K1 K2 E1 E2 R T P /
    coveragePressurePartial alpha K1 K2 P

/-- Printed Eq. (22), the fixed-loading derivative certified below. -/
noncomputable def printedEq22 (alpha K1 K2 E1 E2 R T P : ℝ) : ℝ :=
  printedEq22Numerator alpha K1 K2 E1 E2 R T P /
    coveragePressurePartial alpha K1 K2 P

/-- At fixed `K`, the pressure derivative of a Langmuir site contribution. -/
theorem hasDerivAt_siteCoverage_pressure (weight K P : ℝ)
    (denominatorNonzero : 1 + K * P ≠ 0) :
    HasDerivAt (fun p : ℝ => siteCoverage weight K p)
      (siteCoveragePressurePartial weight K P) P := by
  have numerator : HasDerivAt (fun p : ℝ => weight * K * p) (weight * K) P := by
    convert (hasDerivAt_id P).const_mul (weight * K) using 1
    ring
  have denominator : HasDerivAt (fun p : ℝ => 1 + K * p) K P := by
    convert (hasDerivAt_const P (1 : ℝ)).add
      ((hasDerivAt_id P).const_mul K) using 1
    ring
  unfold siteCoverage siteCoveragePressurePartial
  convert numerator.div denominator denominatorNonzero using 1
  ring

/-- At fixed pressure, the derivative of the first site contribution in `K1`. -/
theorem hasDerivAt_siteCoverage_k1 (weight P K : ℝ)
    (denominatorNonzero : 1 + K * P ≠ 0) :
    HasDerivAt (fun k : ℝ => siteCoverage weight k P)
      (weight * P / (1 + K * P) ^ 2) K := by
  have numerator : HasDerivAt (fun k : ℝ => weight * k * P) (weight * P) K := by
    convert ((hasDerivAt_id K).const_mul weight).mul_const P using 1
    ring
  have denominator : HasDerivAt (fun k : ℝ => 1 + k * P) P K := by
    convert (hasDerivAt_const K (1 : ℝ)).add
      ((hasDerivAt_id K).mul_const P) using 1
    ring
  unfold siteCoverage
  convert numerator.div denominator denominatorNonzero using 1
  ring

/-- Derivative of one site contribution along differentiable `K` and `P` paths. -/
theorem hasDerivAt_siteCoverage_along
    (weight T K' P' : ℝ) (K P : ℝ → ℝ)
    (constantPath : HasDerivAt K K' T) (pressurePath : HasDerivAt P P' T)
    (denominatorNonzero : 1 + K T * P T ≠ 0) :
    HasDerivAt (fun t : ℝ => siteCoverage weight (K t) (P t))
      (weight * P T / (1 + K T * P T) ^ 2 * K' +
        siteCoveragePressurePartial weight (K T) (P T) * P') T := by
  have numerator := (constantPath.const_mul weight).mul pressurePath
  have denominator := (constantPath.mul pressurePath).const_add 1
  unfold siteCoverage siteCoveragePressurePartial
  convert numerator.div denominator denominatorNonzero using 1
  simp only [Pi.mul_apply]
  ring

/-- The full dual-site fixed-loading chain rule, before imposing constancy. -/
theorem hasDerivAt_coverage_along
    (alpha T K1' K2' P' : ℝ) (K1 K2 P : ℝ → ℝ)
    (firstConstantPath : HasDerivAt K1 K1' T)
    (secondConstantPath : HasDerivAt K2 K2' T)
    (pressurePath : HasDerivAt P P' T)
    (firstDenominatorNonzero : 1 + K1 T * P T ≠ 0)
    (secondDenominatorNonzero : 1 + K2 T * P T ≠ 0) :
    HasDerivAt (fun t : ℝ => coverage alpha (K1 t) (K2 t) (P t))
      (coveragePressurePartial alpha (K1 T) (K2 T) (P T) * P' +
        coverageK1Partial alpha (K1 T) (P T) * K1' +
        coverageK2Partial alpha (K2 T) (P T) * K2') T := by
  have firstSite := hasDerivAt_siteCoverage_along (1 - alpha) T K1' P' K1 P
    firstConstantPath pressurePath firstDenominatorNonzero
  have secondSite := hasDerivAt_siteCoverage_along alpha T K2' P' K2 P
    secondConstantPath pressurePath secondDenominatorNonzero
  unfold coverage coveragePressurePartial coverageK1Partial coverageK2Partial
  convert firstSite.add secondSite using 1
  ring

/-- Fixed coverage implies the multivariable derivative relation
`theta_P * P_T + theta_K1 * K1_T + theta_K2 * K2_T = 0`. -/
theorem fixedLoading_derivative_relation
    (alpha c T K1' K2' P' : ℝ) (K1 K2 P : ℝ → ℝ)
    (firstConstantPath : HasDerivAt K1 K1' T)
    (secondConstantPath : HasDerivAt K2 K2' T)
    (pressurePath : HasDerivAt P P' T)
    (firstDenominatorNonzero : 1 + K1 T * P T ≠ 0)
    (secondDenominatorNonzero : 1 + K2 T * P T ≠ 0)
    (fixedLoading : ∀ t, coverage alpha (K1 t) (K2 t) (P t) = c) :
    coveragePressurePartial alpha (K1 T) (K2 T) (P T) * P' +
      coverageK1Partial alpha (K1 T) (P T) * K1' +
      coverageK2Partial alpha (K2 T) (P T) * K2' = 0 := by
  have totalDerivative := hasDerivAt_coverage_along alpha T K1' K2' P' K1 K2 P
    firstConstantPath secondConstantPath pressurePath
    firstDenominatorNonzero secondDenominatorNonzero
  have pathEquality : (fun t => coverage alpha (K1 t) (K2 t) (P t)) =
      (fun _ => c) := funext fixedLoading
  have zeroDerivative : HasDerivAt
      (fun t => coverage alpha (K1 t) (K2 t) (P t)) 0 T := by
    rw [pathEquality]
    exact hasDerivAt_const T c
  exact totalDerivative.unique zeroDerivative

/-- With nonzero `theta_P`, fixed loading gives `P_T = -theta_T / theta_P`. -/
theorem fixedLoading_pressureDerivative
    (alpha c T K1' K2' P' : ℝ) (K1 K2 P : ℝ → ℝ)
    (firstConstantPath : HasDerivAt K1 K1' T)
    (secondConstantPath : HasDerivAt K2 K2' T)
    (pressurePath : HasDerivAt P P' T)
    (firstDenominatorNonzero : 1 + K1 T * P T ≠ 0)
    (secondDenominatorNonzero : 1 + K2 T * P T ≠ 0)
    (fixedLoading : ∀ t, coverage alpha (K1 t) (K2 t) (P t) = c)
    (pressurePartialNonzero :
      coveragePressurePartial alpha (K1 T) (K2 T) (P T) ≠ 0) :
    P' = -(coverageK1Partial alpha (K1 T) (P T) * K1' +
      coverageK2Partial alpha (K2 T) (P T) * K2') /
      coveragePressurePartial alpha (K1 T) (K2 T) (P T) := by
  apply (eq_div_iff pressurePartialNonzero).2
  have relation := fixedLoading_derivative_relation alpha c T K1' K2' P' K1 K2 P
    firstConstantPath secondConstantPath pressurePath
    firstDenominatorNonzero secondDenominatorNonzero fixedLoading
  linarith

/-- Differentiating `A * exp (-E/(R*T))` at nonzero `R` and `T`. -/
theorem hasDerivAt_arrhenius (A E R T : ℝ)
    (gasConstantNonzero : R ≠ 0) (temperatureNonzero : T ≠ 0) :
    HasDerivAt (fun t : ℝ => arrhenius A E R t)
      (arrheniusTemperaturePartial (arrhenius A E R T) E R T) T := by
  have exponentDerivative : HasDerivAt (fun t : ℝ => -E / (R * t))
      (E / (R * T ^ 2)) T := by
    convert (hasDerivAt_const T (-E)).div
      ((hasDerivAt_const T R).mul (hasDerivAt_id T))
      (mul_ne_zero gasConstantNonzero temperatureNonzero) using 1
    field_simp [gasConstantNonzero, temperatureNonzero]
    simp only [Pi.mul_apply, id_eq]
    ring
  unfold arrhenius arrheniusTemperaturePartial
  convert exponentDerivative.exp.const_mul A using 1
  ring

/-- Pure algebra: printed Eq. (22) is exactly `-theta_T / theta_P` after the
Arrhenius derivatives are inserted. -/
theorem printedEq22_eq_neg_temperatureDerivative
    (alpha K1 K2 E1 E2 R T P : ℝ) :
    printedEq22 alpha K1 K2 E1 E2 R T P =
      -(coverageK1Partial alpha K1 P * (K1 * E1 / (R * T ^ 2)) +
        coverageK2Partial alpha K2 P * (K2 * E2 / (R * T ^ 2))) /
        coveragePressurePartial alpha K1 K2 P := by
  unfold printedEq22 printedEq22Numerator
  ring

/-- **Printed Eq. (22) certificate.** Along a fixed-coverage path with
Arrhenius site constants, the pressure derivative equals printed Eq. (22).
The premises require differentiability at `T`, nonzero `R*T`, nonzero Langmuir
denominators, and nonzero `theta_P`. -/
theorem fixedLoading_arrhenius_pressureDerivative_eq22
    (alpha A1 A2 E1 E2 R c T P' : ℝ) (P : ℝ → ℝ)
    (pressurePath : HasDerivAt P P' T)
    (gasConstantNonzero : R ≠ 0) (temperatureNonzero : T ≠ 0)
    (firstDenominatorNonzero : 1 + arrhenius A1 E1 R T * P T ≠ 0)
    (secondDenominatorNonzero : 1 + arrhenius A2 E2 R T * P T ≠ 0)
    (fixedLoading : ∀ t, coverage alpha (arrhenius A1 E1 R t)
      (arrhenius A2 E2 R t) (P t) = c)
    (pressurePartialNonzero : coveragePressurePartial alpha
      (arrhenius A1 E1 R T) (arrhenius A2 E2 R T) (P T) ≠ 0) :
    P' = printedEq22 alpha (arrhenius A1 E1 R T) (arrhenius A2 E2 R T)
      E1 E2 R T (P T) := by
  calc
    P' = -(coverageK1Partial alpha (arrhenius A1 E1 R T) (P T) *
          arrheniusTemperaturePartial (arrhenius A1 E1 R T) E1 R T +
        coverageK2Partial alpha (arrhenius A2 E2 R T) (P T) *
          arrheniusTemperaturePartial (arrhenius A2 E2 R T) E2 R T) /
        coveragePressurePartial alpha (arrhenius A1 E1 R T)
          (arrhenius A2 E2 R T) (P T) :=
      fixedLoading_pressureDerivative alpha c T
        (arrheniusTemperaturePartial (arrhenius A1 E1 R T) E1 R T)
        (arrheniusTemperaturePartial (arrhenius A2 E2 R T) E2 R T)
        P' (fun t => arrhenius A1 E1 R t) (fun t => arrhenius A2 E2 R t) P
        (hasDerivAt_arrhenius A1 E1 R T gasConstantNonzero temperatureNonzero)
        (hasDerivAt_arrhenius A2 E2 R T gasConstantNonzero temperatureNonzero)
        pressurePath firstDenominatorNonzero secondDenominatorNonzero
        fixedLoading pressurePartialNonzero
    _ = printedEq22 alpha (arrhenius A1 E1 R T) (arrhenius A2 E2 R T)
        E1 E2 R T (P T) := by
      unfold printedEq22 printedEq22Numerator arrheniusTemperaturePartial
      ring

/-- Exact algebraic counterexample to printed Eq. (21).  At these values its
right side is `3`, whereas the certified Eq. (22) right side is `-1`. -/
theorem printedEq21_counterexample_value :
    printedEq21 0 1 2 1 1 1 1 1 = 3 := by
  norm_num [printedEq21, printedEq21Numerator, coverageK1Partial,
    coverageK2Partial, coveragePressurePartial, siteCoveragePressurePartial]

/-- The same exact point evaluates printed Eq. (22) to `-1`. -/
theorem printedEq22_counterexample_value :
    printedEq22 0 1 2 1 1 1 1 1 = -1 := by
  norm_num [printedEq22, printedEq22Numerator, coverageK1Partial,
    coverageK2Partial, coveragePressurePartial, siteCoveragePressurePartial]

/-- Printed Eqs. (21) and (22) differ at an exact rational point. -/
theorem printedEq21_ne_printedEq22_counterexample :
    printedEq21 0 1 2 1 1 1 1 1 ≠ printedEq22 0 1 2 1 1 1 1 1 := by
  rw [printedEq21_counterexample_value, printedEq22_counterexample_value]
  norm_num

/-- Merely correcting Eq. (21)'s sign does not fix its product-of-sums
numerator: at the same point `-Eq21 = -3`, still unequal to `Eq22 = -1`. -/
theorem neg_printedEq21_ne_printedEq22_counterexample :
    -printedEq21 0 1 2 1 1 1 1 1 ≠ printedEq22 0 1 2 1 1 1 1 1 := by
  rw [printedEq21_counterexample_value, printedEq22_counterexample_value]
  norm_num

#print axioms hasDerivAt_siteCoverage_pressure
#print axioms hasDerivAt_siteCoverage_k1
#print axioms hasDerivAt_siteCoverage_along
#print axioms hasDerivAt_coverage_along
#print axioms fixedLoading_derivative_relation
#print axioms fixedLoading_pressureDerivative
#print axioms hasDerivAt_arrhenius
#print axioms printedEq22_eq_neg_temperatureDerivative
#print axioms fixedLoading_arrhenius_pressureDerivative_eq22
#print axioms printedEq21_counterexample_value
#print axioms printedEq22_counterexample_value
#print axioms printedEq21_ne_printedEq22_counterexample
#print axioms neg_printedEq21_ne_printedEq22_counterexample

end GeoLean.Dynamics.DualSiteIsostericDerivative
