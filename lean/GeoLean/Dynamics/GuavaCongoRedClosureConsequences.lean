import GeoLean.Dynamics.GuavaCongoRedKinetics

/-!
# Bounded consequences of the guava/Congo-red printed closures

Ojedokun and Bello, *Kinetic modeling of liquid-phase adsorption of Congo red
dye using guava leaf-based activated carbon*, Applied Water Science 7
(2017), 1965--1977, DOI `10.1007/s13201-015-0375-y`; original PDF SHA-256
`95868e2bf960c4f6cd08053cbc8461c50eece74163d5f832da326260ec90c707`.
The source anchors are physical pages 3--5, printed pages 1967--1969,
Eqs. (4), (10), (11), and (16).

This module proves only algebraic parameter recovery and exact asymptotic or
monotonicity consequences of the printed closures and the explicit exact
solutions in `GuavaCongoRedKinetics`. The kinetic ODEs and initial conditions
remain modeling premises. No experimental fit, fitted parameter, uniqueness,
mechanism, numerical replay, or whole-paper conclusion is certified.

The source's kinetic sign/unit discrepancies, thermodynamic standard-state and
unit issues, and other printed inconsistencies remain blockers in the source
review. In particular, the real-scalar results below assume coherent units and
do not repair the printed `k₂` units.
-/

namespace GeoLean.Dynamics.GuavaCongoRedClosureConsequences

open Filter Set
open GeoLean.Dynamics.GuavaCongoRedKinetics

/-- Freundlich Eq. (4) recovers the logarithmic capacity parameter on its
positive logarithm domain. -/
theorem freundlich_logCapacity_recovery {qe Ce KF n : ℝ}
    (equilibriumPositive : 0 < qe) (concentrationPositive : 0 < Ce)
    (capacityPositive : 0 < KF) (exponentNonzero : n ≠ 0)
    (freundlich : Real.log qe = (1 / n) * Real.log Ce + Real.log KF) :
    Real.log KF = Real.log qe - Real.log Ce / n := by
  have _positiveDomain : 0 < qe ∧ 0 < Ce ∧ 0 < KF :=
    ⟨equilibriumPositive, concentrationPositive, capacityPositive⟩
  rw [freundlich]
  field_simp [exponentNonzero]
  ring

/-- Freundlich Eq. (4) recovers the reciprocal exponent from the logarithmic
slope. A non-unit concentration supplies the additional nonzero divisor. -/
theorem freundlich_reciprocalExponent_recovery {qe Ce KF n : ℝ}
    (equilibriumPositive : 0 < qe) (concentrationPositive : 0 < Ce)
    (capacityPositive : 0 < KF) (exponentNonzero : n ≠ 0)
    (logConcentrationNonzero : Real.log Ce ≠ 0)
    (freundlich : Real.log qe = (1 / n) * Real.log Ce + Real.log KF) :
    (Real.log qe - Real.log KF) / Real.log Ce = 1 / n := by
  have _positiveDomain : 0 < qe ∧ 0 < Ce ∧ 0 < KF :=
    ⟨equilibriumPositive, concentrationPositive, capacityPositive⟩
  rw [freundlich]
  field_simp [exponentNonzero, logConcentrationNonzero]
  ring

/-- When the logarithmic capacity residual is nonzero, Freundlich Eq. (4)
also recovers the exponent `n` itself. -/
theorem freundlich_exponent_recovery {qe Ce KF n : ℝ}
    (equilibriumPositive : 0 < qe) (concentrationPositive : 0 < Ce)
    (capacityPositive : 0 < KF) (exponentNonzero : n ≠ 0)
    (logCapacityResidualNonzero : Real.log qe - Real.log KF ≠ 0)
    (freundlich : Real.log qe = (1 / n) * Real.log Ce + Real.log KF) :
    n = Real.log Ce / (Real.log qe - Real.log KF) := by
  have _positiveDomain : 0 < qe ∧ 0 < Ce ∧ 0 < KF :=
    ⟨equilibriumPositive, concentrationPositive, capacityPositive⟩
  have residualFormula :
      Real.log qe - Real.log KF = (1 / n) * Real.log Ce := by
    linarith
  have logConcentrationNonzero : Real.log Ce ≠ 0 := by
    intro logConcentrationZero
    apply logCapacityResidualNonzero
    rw [residualFormula, logConcentrationZero, mul_zero]
  rw [residualFormula]
  field_simp [exponentNonzero, logConcentrationNonzero]

/-- Exponentiating Arrhenius Eq. (16) recovers `k₂ = A exp (-Ea/(R T))`.
The nonzero `R,T` premises preserve the printed physical domain. -/
theorem arrhenius_exponential_recovery {k2 A Ea R T : ℝ}
    (ratePositive : 0 < k2) (prefactorPositive : 0 < A)
    (gasConstantNonzero : R ≠ 0) (temperatureNonzero : T ≠ 0)
    (arrhenius : Real.log k2 = Real.log A - Ea / (R * T)) :
    k2 = A * Real.exp (-Ea / (R * T)) := by
  have _nonzeroDomain : R ≠ 0 ∧ T ≠ 0 :=
    ⟨gasConstantNonzero, temperatureNonzero⟩
  calc
    k2 = Real.exp (Real.log k2) := (Real.exp_log ratePositive).symm
    _ = Real.exp (Real.log A - Ea / (R * T)) := by rw [arrhenius]
    _ = Real.exp (Real.log A + (-Ea / (R * T))) := by congr 1; ring
    _ = A * Real.exp (-Ea / (R * T)) := by
      rw [Real.exp_add, Real.exp_log prefactorPositive]

/-- The exact pseudo-first-order equilibrium residual is the initial residual
multiplied by the exponential damping factor. -/
theorem pseudoFirst_residual (qe q0 k1 t : ℝ) :
    qe - pseudoFirstSolution qe q0 k1 t =
      (qe - q0) * Real.exp (-k1 * t) := by
  unfold pseudoFirstSolution
  ring

/-- The exact absolute pseudo-first-order residual factors into the initial
absolute residual and the positive exponential damping factor. -/
theorem pseudoFirst_abs_residual (qe q0 k1 t : ℝ) :
    |qe - pseudoFirstSolution qe q0 k1 t| =
      |qe - q0| * Real.exp (-k1 * t) := by
  rw [pseudoFirst_residual, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- For positive `k₁`, the exact pseudo-first-order solution tends to its
prescribed equilibrium parameter at infinite time. -/
theorem pseudoFirst_tendsto_equilibrium (qe q0 k1 : ℝ)
    (ratePositive : 0 < k1) :
    Tendsto (pseudoFirstSolution qe q0 k1) atTop (nhds qe) := by
  have exponentToNegInfinity :
      Tendsto (fun t : ℝ => -k1 * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr ratePositive)
  have exponentialToZero :
      Tendsto (fun t : ℝ => Real.exp (-k1 * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp exponentToNegInfinity
  unfold pseudoFirstSolution
  simpa only [mul_zero, add_zero] using
    (exponentialToZero.const_mul (q0 - qe)).const_add qe

/-- With positive `k₁` and initial uptake below equilibrium, the exact
pseudo-first-order solution increases strictly toward equilibrium. -/
theorem pseudoFirst_strictMono_of_initial_lt (qe q0 k1 : ℝ)
    (ratePositive : 0 < k1) (initialBelow : q0 < qe) :
    StrictMono (pseudoFirstSolution qe q0 k1) := by
  intro s t timeOrder
  have exponentialOrder :
      Real.exp (-k1 * t) < Real.exp (-k1 * s) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have productPositive :
      0 < (q0 - qe) * (Real.exp (-k1 * t) - Real.exp (-k1 * s)) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr initialBelow) (sub_neg.mpr exponentialOrder)
  unfold pseudoFirstSolution
  nlinarith

/-- With positive `k₁` and initial uptake above equilibrium, the exact
pseudo-first-order solution decreases strictly toward equilibrium. -/
theorem pseudoFirst_strictAnti_of_initial_gt (qe q0 k1 : ℝ)
    (ratePositive : 0 < k1) (initialAbove : qe < q0) :
    StrictAnti (pseudoFirstSolution qe q0 k1) := by
  intro s t timeOrder
  have exponentialOrder :
      Real.exp (-k1 * t) < Real.exp (-k1 * s) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have productNegative :
      (q0 - qe) * (Real.exp (-k1 * t) - Real.exp (-k1 * s)) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr initialAbove) (sub_neg.mpr exponentialOrder)
  unfold pseudoFirstSolution
  nlinarith

/-- On the positive-parameter, nonnegative-time branch, the exact
pseudo-second-order denominator is strictly positive. -/
theorem pseudoSecond_denominator_pos {qe k2 t : ℝ}
    (equilibriumPositive : 0 < qe) (ratePositive : 0 < k2)
    (timeNonnegative : 0 ≤ t) : 0 < 1 + k2 * qe * t :=
  pseudoSecondDenominator_pos equilibriumPositive ratePositive timeNonnegative

/-- The exact pseudo-second-order equilibrium residual is `qe/(1+k₂qe t)` on
the positive-parameter, nonnegative-time branch. -/
theorem pseudoSecond_residual {qe k2 t : ℝ}
    (equilibriumPositive : 0 < qe) (ratePositive : 0 < k2)
    (timeNonnegative : 0 ≤ t) :
    qe - pseudoSecondSolution qe k2 t = qe / (1 + k2 * qe * t) := by
  have denominatorNonzero : 1 + k2 * qe * t ≠ 0 :=
    ne_of_gt (pseudoSecond_denominator_pos equilibriumPositive ratePositive timeNonnegative)
  unfold pseudoSecondSolution
  field_simp [denominatorNonzero]
  ring

/-- The exact pseudo-second-order solution is nonnegative for positive
parameters and nonnegative time. -/
theorem pseudoSecondSolution_nonneg {qe k2 t : ℝ}
    (equilibriumPositive : 0 < qe) (ratePositive : 0 < k2)
    (timeNonnegative : 0 ≤ t) : 0 ≤ pseudoSecondSolution qe k2 t := by
  unfold pseudoSecondSolution
  exact div_nonneg
    (mul_nonneg (mul_nonneg ratePositive.le (sq_nonneg qe)) timeNonnegative)
    (pseudoSecond_denominator_pos equilibriumPositive ratePositive timeNonnegative).le

/-- For positive time and positive parameters, the exact pseudo-second-order
solution remains strictly below equilibrium. -/
theorem pseudoSecondSolution_lt_equilibrium {qe k2 t : ℝ}
    (equilibriumPositive : 0 < qe) (ratePositive : 0 < k2)
    (timePositive : 0 < t) : pseudoSecondSolution qe k2 t < qe := by
  have residualPositive :
      0 < qe / (1 + k2 * qe * t) :=
    div_pos equilibriumPositive
      (pseudoSecond_denominator_pos equilibriumPositive ratePositive timePositive.le)
  rw [← pseudoSecond_residual equilibriumPositive ratePositive timePositive.le] at residualPositive
  linarith

/-- For positive `qe,k₂`, the exact pseudo-second-order solution tends to `qe`
at infinite time. This is a limit of the prescribed formula, not an
experimental equilibration-time claim. -/
theorem pseudoSecond_tendsto_equilibrium (qe k2 : ℝ)
    (equilibriumPositive : 0 < qe) (ratePositive : 0 < k2) :
    Tendsto (pseudoSecondSolution qe k2) atTop (nhds qe) := by
  have denominatorDiverges :
      Tendsto (fun t : ℝ => 1 + k2 * qe * t) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      (Tendsto.const_mul_atTop (mul_pos ratePositive equilibriumPositive) tendsto_id)
  have inverseToZero :
      Tendsto (fun t : ℝ => (1 + k2 * qe * t)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp denominatorDiverges
  have residualToZero :
      Tendsto (fun t : ℝ => qe / (1 + k2 * qe * t)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using inverseToZero.const_mul qe
  have differenceToEquilibrium :
      Tendsto (fun t : ℝ => qe - qe / (1 + k2 * qe * t)) atTop (nhds qe) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub residualToZero
  apply differenceToEquilibrium.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t timeNonnegative
  rw [← pseudoSecond_residual equilibriumPositive ratePositive timeNonnegative]
  ring

#print axioms freundlich_logCapacity_recovery
#print axioms freundlich_reciprocalExponent_recovery
#print axioms freundlich_exponent_recovery
#print axioms arrhenius_exponential_recovery
#print axioms pseudoFirst_residual
#print axioms pseudoFirst_abs_residual
#print axioms pseudoFirst_tendsto_equilibrium
#print axioms pseudoFirst_strictMono_of_initial_lt
#print axioms pseudoFirst_strictAnti_of_initial_gt
#print axioms pseudoSecond_denominator_pos
#print axioms pseudoSecond_residual
#print axioms pseudoSecondSolution_nonneg
#print axioms pseudoSecondSolution_lt_equilibrium
#print axioms pseudoSecond_tendsto_equilibrium

end GeoLean.Dynamics.GuavaCongoRedClosureConsequences
