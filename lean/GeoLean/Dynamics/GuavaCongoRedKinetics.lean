import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bounded algebra and exact kinetic solutions for Congo-red batch adsorption

Ojedokun and Bello, *Kinetic modeling of liquid-phase adsorption of Congo red
dye using guava leaf-based activated carbon*, Applied Water Science 7
(2017), 1965--1977, DOI `10.1007/s13201-015-0375-y`; original PDF SHA-256
`95868e2bf960c4f6cd08053cbc8461c50eece74163d5f832da326260ec90c707`.
The source anchors are physical pages 2--5, printed pages 1966--1969,
Eqs. (1)--(16).

This module certifies only explicit algebraic identities and exact solutions
of the two constant-coefficient kinetic ODEs whose integrated forms are printed
as Eqs. (10) and (11). The ODEs and initial conditions are stated here as
modeling premises; the article prints the integrated fitting forms, not a
well-posedness proof. The pseudo-second-order formula uses `q(0) = 0` and the
pseudo-first-order formula uses an arbitrary `q(0) = q0`. No experimental
fit, regression coefficient, table value, thermodynamic interpretation, or
whole-paper claim is certified.

In particular, the module does not silently repair the source's Eq. (8), its
sign description below Eq. (10), the negative D--R coefficients in Tables 6
and 7, or the inconsistent kinetic units. Those source issues remain holds in
the accompanying review.
-/

namespace GeoLean.Dynamics.GuavaCongoRedKinetics

/-- Batch uptake in Eq. (1), with concentration times volume divided by dry
adsorbent mass. Coherent units give `q` in mass adsorbate per mass adsorbent. -/
noncomputable def batchUptake (C0 Ce V m : ℝ) : ℝ := (C0 - Ce) / m * V

/-- The dimensionless Langmuir separation factor in Eq. (3). -/
noncomputable def separationFactor (KL C0 : ℝ) : ℝ := 1 / (1 + KL * C0)

/-- Exact solution of `q' = k₁ (qe - q)` with `q(0) = q0`. Its logarithmic
 residual is the printed pseudo-first-order Eq. (10). -/
noncomputable def pseudoFirstSolution (qe q0 k1 t : ℝ) : ℝ :=
  qe + (q0 - qe) * Real.exp (-k1 * t)

/-- Exact zero-initial-uptake solution of `q' = k₂ (qe - q)^2`. Its reciprocal
 form is the printed pseudo-second-order Eq. (11). -/
noncomputable def pseudoSecondSolution (qe k2 t : ℝ) : ℝ :=
  k2 * qe ^ 2 * t / (1 + k2 * qe * t)

/-- Eq. (1) is an exact finite batch mass balance whenever `m ≠ 0`. -/
theorem batchUptake_mass_balance {C0 Ce V m : ℝ} (massNonzero : m ≠ 0) :
    m * batchUptake C0 Ce V m = (C0 - Ce) * V := by
  unfold batchUptake
  field_simp [massNonzero]

/-- Positive affinity and highest initial concentration make the separation
 factor strictly positive. -/
theorem separationFactor_pos {KL C0 : ℝ}
    (affinityPositive : 0 < KL) (concentrationPositive : 0 < C0) :
    0 < separationFactor KL C0 := by
  unfold separationFactor
  positivity

/-- On the same positive domain, the separation factor is strictly below one. -/
theorem separationFactor_lt_one {KL C0 : ℝ}
    (affinityPositive : 0 < KL) (concentrationPositive : 0 < C0) :
    separationFactor KL C0 < 1 := by
  unfold separationFactor
  apply (div_lt_one (by positivity : 0 < 1 + KL * C0)).2
  nlinarith [mul_pos affinityPositive concentrationPositive]

/-- The nonlinear Langmuir uptake implies the printed linearized Eq. (2), with
 all physical divisions protected by explicit nonzero premises. -/
theorem langmuir_linearized_of_nonlinear {Ce qe qm KL : ℝ}
    (CeNonzero : Ce ≠ 0) (qmNonzero : qm ≠ 0) (KLNonzero : KL ≠ 0)
    (nonlinear : qe = qm * KL * Ce / (1 + KL * Ce)) :
    Ce / qe = Ce / qm + 1 / (KL * qm) := by
  rw [nonlinear]
  field_simp [CeNonzero, qmNonzero, KLNonzero]
  ring

/-- Eq. (6) is the exact logarithm-product expansion of Temkin Eq. (5) on the
 positive-concentration and positive-binding-constant domain. -/
theorem temkin_log_product (B KT Ce : ℝ)
    (bindingPositive : 0 < KT) (concentrationPositive : 0 < Ce) :
    B * Real.log (KT * Ce) = B * Real.log KT + B * Real.log Ce := by
  rw [Real.log_mul (ne_of_gt bindingPositive) (ne_of_gt concentrationPositive)]
  ring

/-- Taking logarithms of the printed D--R Eq. (7) gives its linear fitting
 form. This theorem deliberately uses the printed `-K ξ²` exponent and does not
 assert that Eq. (8) is the standard D--R potential. -/
theorem dubinin_radushkevich_log_form {qe qm K xi : ℝ}
    (capacityPositive : 0 < qm)
    (isotherm : qe = qm * Real.exp (-K * xi ^ 2)) :
    Real.log qe = Real.log qm - K * xi ^ 2 := by
  rw [isotherm, Real.log_mul (ne_of_gt capacityPositive) (Real.exp_ne_zero _),
    Real.log_exp]
  ring

/-- Eq. (9) is positive precisely on the declared positive-coefficient branch;
 negative tabulated coefficients are outside this theorem's domain. -/
theorem dubinin_radushkevich_energy_pos {B : ℝ} (coefficientPositive : 0 < B) :
    0 < 1 / Real.sqrt (2 * B) := by
  positivity

/-- The pseudo-first-order exact formula satisfies its arbitrary initial
 condition. -/
theorem pseudoFirstSolution_initial (qe q0 k1 : ℝ) :
    pseudoFirstSolution qe q0 k1 0 = q0 := by
  simp [pseudoFirstSolution]

/-- The pseudo-first-order exact formula solves `q' = k₁(qe-q)`. -/
theorem pseudoFirstSolution_hasDerivAt (qe q0 k1 t : ℝ) :
    HasDerivAt (pseudoFirstSolution qe q0 k1)
      (k1 * (qe - pseudoFirstSolution qe q0 k1 t)) t := by
  unfold pseudoFirstSolution
  convert (((hasDerivAt_id t).const_mul (-k1)).exp.const_mul
    (q0 - qe)).const_add qe using 1
  simp only [id_eq]
  ring

/-- With zero initial uptake and positive equilibrium uptake, the exact
 solution gives the printed logarithmic Eq. (10), including slope `-k₁`.
 For nonzero `q0`, the intercept would instead be `log(qe-q0)`. -/
theorem pseudoFirstSolution_log_residual {qe k1 t : ℝ}
    (equilibriumPositive : 0 < qe) :
    Real.log (qe - pseudoFirstSolution qe 0 k1 t) =
      Real.log qe - k1 * t := by
  rw [show qe - pseudoFirstSolution qe 0 k1 t =
    qe * Real.exp (-k1 * t) by unfold pseudoFirstSolution; ring,
    Real.log_mul (ne_of_gt equilibriumPositive) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- The zero-initial-uptake pseudo-second-order formula has exactly zero uptake
 at time zero. -/
theorem pseudoSecondSolution_initial (qe k2 : ℝ) :
    pseudoSecondSolution qe k2 0 = 0 := by
  simp [pseudoSecondSolution]

/-- The pseudo-second-order denominator is positive for positive parameters and
 nonnegative time. -/
theorem pseudoSecondDenominator_pos {qe k2 t : ℝ}
    (equilibriumPositive : 0 < qe) (ratePositive : 0 < k2)
    (timeNonnegative : 0 ≤ t) : 0 < 1 + k2 * qe * t := by
  have productNonnegative : 0 ≤ k2 * qe * t :=
    mul_nonneg (mul_nonneg ratePositive.le equilibriumPositive.le) timeNonnegative
  linarith

/-- The exact zero-initial-uptake formula solves the constant-coefficient
 pseudo-second-order ODE away from its singular denominator. -/
theorem pseudoSecondSolution_hasDerivAt {qe k2 t : ℝ}
    (equilibriumNonzero : qe ≠ 0) (denominatorNonzero : 1 + k2 * qe * t ≠ 0) :
    HasDerivAt (pseudoSecondSolution qe k2)
      (k2 * (qe - pseudoSecondSolution qe k2 t) ^ 2) t := by
  have numeratorDerivative :
      HasDerivAt (fun s : ℝ => k2 * qe ^ 2 * s) (k2 * qe ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (k2 * qe ^ 2)
  have denominatorDerivative :
      HasDerivAt (fun s : ℝ => 1 + k2 * qe * s) (k2 * qe) t := by
    simpa using (hasDerivAt_id t).const_mul (k2 * qe) |>.const_add 1
  unfold pseudoSecondSolution
  convert numeratorDerivative.div denominatorDerivative denominatorNonzero using 1
  field_simp [denominatorNonzero, equilibriumNonzero]
  ring

/-- Algebraic division of the exact pseudo-second-order solution yields the
 printed Eq. (11) at nonzero time and on nonzero physical denominators. -/
theorem pseudoSecondSolution_linearized {qe k2 t : ℝ}
    (equilibriumNonzero : qe ≠ 0) (rateNonzero : k2 ≠ 0)
    (timeNonzero : t ≠ 0) (denominatorNonzero : 1 + k2 * qe * t ≠ 0) :
    t / pseudoSecondSolution qe k2 t = 1 / (k2 * qe ^ 2) + t / qe := by
  unfold pseudoSecondSolution
  have solutionNonzero : k2 * qe ^ 2 * t / (1 + k2 * qe * t) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero rateNonzero (pow_ne_zero 2 equilibriumNonzero))
      timeNonzero) denominatorNonzero
  field_simp [solutionNonzero, equilibriumNonzero, rateNonzero, timeNonzero,
    denominatorNonzero]

/-- Combining the printed van't Hoff Eq. (14) and Gibbs Eq. (15) gives the
 standard identity `ΔG° = ΔH° - TΔS°` under nonzero `R,T`. -/
theorem gibbs_energy_from_vant_hoff {R T KL DeltaS DeltaH : ℝ}
    (gasConstantNonzero : R ≠ 0) (temperatureNonzero : T ≠ 0)
    (vanthoff : Real.log KL = DeltaS / R - DeltaH / (R * T)) :
    -R * T * Real.log KL = DeltaH - T * DeltaS := by
  rw [vanthoff]
  field_simp [gasConstantNonzero, temperatureNonzero]
  ring

#print axioms batchUptake
#print axioms separationFactor
#print axioms pseudoFirstSolution
#print axioms pseudoSecondSolution
#print axioms batchUptake_mass_balance
#print axioms separationFactor_pos
#print axioms separationFactor_lt_one
#print axioms langmuir_linearized_of_nonlinear
#print axioms temkin_log_product
#print axioms dubinin_radushkevich_log_form
#print axioms dubinin_radushkevich_energy_pos
#print axioms pseudoFirstSolution_initial
#print axioms pseudoFirstSolution_hasDerivAt
#print axioms pseudoFirstSolution_log_residual
#print axioms pseudoSecondSolution_initial
#print axioms pseudoSecondDenominator_pos
#print axioms pseudoSecondSolution_hasDerivAt
#print axioms pseudoSecondSolution_linearized
#print axioms gibbs_energy_from_vant_hoff

end GeoLean.Dynamics.GuavaCongoRedKinetics
