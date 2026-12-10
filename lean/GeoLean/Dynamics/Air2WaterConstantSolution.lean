import GeoLean.Dynamics.Air2WaterReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Frozen-coefficient exact solution of the Air2Water equation

This module advances Piccolroaz, Toffolon, and Majone (2013), DOI
`10.5194/hess-17-3323-2013`, Eq. (6), using the definitions from
`GeoLean.Dynamics.Air2WaterReduction`. It deliberately treats a restricted
approximation regime, not the full time-varying nonlinear model.

On an interval `[t0,t1]`, `p`, `Ta`, and normalized depth `delta` are fixed,
and the complete non-water-temperature forcing
`p1*cos(2*pi*(t/tyr-p2))+p3+p4*Ta` is assumed equal to its value at `t0`.
Thus both seasonal phase forcing and depth-induced heat capacity are frozen.
Since Eq. (7) generally makes depth depend on water temperature, constant
`delta` is an additional approximation, not a consequence of the earlier
module. Periodic forcing, branch switching, turnover residuals, calibration,
and observations are outside this module's scope.

With `F` equal to the frozen forcing, Eq. (6) becomes
`T' = (F + (p5-p4)*T)/delta`. Its damping rate is
`kappa = (p4-p5)/delta`, and its equilibrium is
`Teq = F/(p4-p5)` when `p4 ≠ p5`. For initial water temperature `T0` at `t0`,
the unique interval solution is
`Teq + (T0-Teq)*exp(-kappa*(t-t0))`.
If `delta > 0` and `p5 < p4`, then `kappa > 0` and the solution converges to
`Teq` as time tends to infinity. These sign hypotheses are consistent with
the source's stabilizing air-water exchange regime, but no calibrated sign or
numerical parameter value is inferred here.

Units remain those of the source: temperatures and `T0` are in degrees
Celsius, `t`, `t0`, `t1`, and `tyr` use one consistent time unit, `delta` is
dimensionless, `p4` and `p5` are inverse time, `kappa` is inverse time, and
`F/(p4-p5)` is temperature. The exponential argument is therefore
nondimensional. All physical constants and forcing values are explicit real
parameters. No initial value is selected by this module.
-/

namespace GeoLean.Dynamics.Air2WaterConstantSolution

open Set Filter
open GeoLean.Dynamics.Air2WaterReduction
open scoped Topology

/- Fixed physical coefficients and frozen forcing are intentional premises,
even in elementary conclusions that do not consume every domain hypothesis. -/
set_option linter.unusedVariables false

/-- The complete Eq. (6) forcing after removing the terms containing `Tw`.
Freezing this expression also freezes the seasonal cosine contribution. -/
noncomputable def eq6Forcing (p : ReducedParameters) (t tyr Ta : ℝ) : ℝ :=
  p.p1 * Real.cos (2 * Real.pi * (t / tyr - p.p2)) + p.p3 + p.p4 * Ta

/-- Exponential damping rate of the frozen-coefficient Eq. (6). -/
noncomputable def dampingRate (p : ReducedParameters) (delta : ℝ) : ℝ :=
  (p.p4 - p.p5) / delta

/-- Equilibrium water temperature for the frozen forcing. The normalized
depth cancels between the forcing and the water-temperature coefficient. -/
noncomputable def equilibriumTemperature
    (p : ReducedParameters) (t tyr Ta : ℝ) : ℝ :=
  eq6Forcing p t tyr Ta / (p.p4 - p.p5)

/-- Exact frozen-forcing solution with initial water temperature `T0` at
`t0`. The forcing is evaluated at `t0`, and the formula is meaningful for the
Eq. (6) equilibrium form when `p4-p5` and `delta` are nonzero. -/
noncomputable def exactConstantSolution
    (p : ReducedParameters) (tyr Ta delta t0 T0 : ℝ) (t : ℝ) : ℝ :=
  equilibriumTemperature p t0 tyr Ta +
    (T0 - equilibriumTemperature p t0 tyr Ta) *
      Real.exp (-dampingRate p delta * (t - t0))

/-- Eq. (6) is affine in water temperature with explicitly separated forcing. -/
theorem reducedTendency_eq_constant_forcing
    (p : ReducedParameters) (t tyr Ta Tw delta : ℝ) :
    reducedTendency p t tyr Ta Tw delta =
      (1 / delta) * (eq6Forcing p t tyr Ta + (p.p5 - p.p4) * Tw) := by
  unfold reducedTendency eq6Forcing
  ring

/-- Positive normalized depth and `p4 > p5` give a positive damping rate. -/
theorem dampingRate_pos
    (p : ReducedParameters) (delta : ℝ)
    (deltaPositive : 0 < delta) (stableSign : p.p5 < p.p4) :
    0 < dampingRate p delta := by
  exact div_pos (sub_pos.mpr stableSign) deltaPositive

/-- With nonzero depth and water-temperature coefficient, Eq. (6) has the
standard damping form around its frozen-forcing equilibrium. -/
theorem reducedTendency_eq_damping
    (p : ReducedParameters) (t tyr Ta Tw delta : ℝ)
    (deltaNonzero : delta ≠ 0) (dampingNonzero : p.p4 - p.p5 ≠ 0) :
    reducedTendency p t tyr Ta Tw delta =
      dampingRate p delta * (equilibriumTemperature p t tyr Ta - Tw) := by
  rw [reducedTendency_eq_constant_forcing]
  unfold dampingRate equilibriumTemperature
  field_simp [deltaNonzero, dampingNonzero]
  ring

/-- The frozen-forcing equilibrium has exactly zero reduced Eq. (6) tendency. -/
theorem equilibrium_satisfies_reduced_eq6
    (p : ReducedParameters) (t tyr Ta delta : ℝ)
    (deltaNonzero : delta ≠ 0) (dampingNonzero : p.p4 - p.p5 ≠ 0) :
    reducedTendency p t tyr Ta (equilibriumTemperature p t tyr Ta) delta = 0 := by
  rw [reducedTendency_eq_damping p t tyr Ta
    (equilibriumTemperature p t tyr Ta) delta deltaNonzero dampingNonzero]
  ring

/-- The exact formula satisfies the explicitly supplied initial condition. -/
theorem exactConstantSolution_initial
    (p : ReducedParameters) (tyr Ta delta t0 T0 : ℝ) :
    exactConstantSolution p tyr Ta delta t0 T0 t0 = T0 := by
  simp [exactConstantSolution]

/-- Derivative of the exact formula in damping form. This derivative theorem
holds algebraically for every real rate; physical decay additionally requires
`dampingRate_pos`. -/
theorem exactConstantSolution_hasDerivAt
    (p : ReducedParameters) (tyr Ta delta t0 T0 t : ℝ) :
    HasDerivAt (exactConstantSolution p tyr Ta delta t0 T0)
      (dampingRate p delta *
        (equilibriumTemperature p t0 tyr Ta -
          exactConstantSolution p tyr Ta delta t0 T0 t)) t := by
  unfold exactConstantSolution
  have derivativeFormula := (((((hasDerivAt_id t).sub_const t0).const_mul
    (-dampingRate p delta)).exp.const_mul
      (T0 - equilibriumTemperature p t0 tyr Ta)).const_add
        (equilibriumTemperature p t0 tyr Ta))
  simp only [id_eq, mul_one] at derivativeFormula
  convert derivativeFormula using 1
  ring

/-- The exact formula solves frozen Eq. (6) with forcing evaluated at `t0`. -/
theorem exactConstantSolution_satisfies_reduced_eq6
    (p : ReducedParameters) (tyr Ta delta t0 T0 t : ℝ)
    (deltaNonzero : delta ≠ 0) (dampingNonzero : p.p4 - p.p5 ≠ 0) :
    HasDerivAt (exactConstantSolution p tyr Ta delta t0 T0)
      (reducedTendency p t0 tyr Ta
        (exactConstantSolution p tyr Ta delta t0 T0 t) delta) t := by
  rw [reducedTendency_eq_damping p t0 tyr Ta
    (exactConstantSolution p tyr Ta delta t0 T0 t) delta
    deltaNonzero dampingNonzero]
  exact exactConstantSolution_hasDerivAt p tyr Ta delta t0 T0 t

/-- Existence and uniqueness on a closed interval for the frozen-forcing Eq.
(6). Any interval solution with the same initial value equals the exact
exponential formula. The proof uses the integrating factor
`exp(kappa*(t-t0))`; it is not an Euler approximation or convergence claim. -/
theorem constant_forcing_solution_eq_exact
    (p : ReducedParameters) (tyr Ta delta t0 t1 T0 : ℝ)
    (T : ℝ → ℝ)
    (deltaNonzero : delta ≠ 0) (dampingNonzero : p.p4 - p.p5 ≠ 0)
    (forcingConstant : ∀ t ∈ Icc t0 t1,
      eq6Forcing p t tyr Ta = eq6Forcing p t0 tyr Ta)
    (solutionODE : ∀ t ∈ Icc t0 t1,
      HasDerivWithinAt T (reducedTendency p t tyr Ta (T t) delta)
        (Icc t0 t1) t)
    (initialCondition : T t0 = T0)
    (x : ℝ) (xInInterval : x ∈ Icc t0 t1) :
    T x = exactConstantSolution p tyr Ta delta t0 T0 x := by
  have tendencyAtInitialPhase (t : ℝ) (ht : t ∈ Icc t0 t1) :
      reducedTendency p t tyr Ta (T t) delta =
        dampingRate p delta * (equilibriumTemperature p t0 tyr Ta - T t) := by
    rw [reducedTendency_eq_constant_forcing, forcingConstant t ht]
    have dampingForm := reducedTendency_eq_damping p t0 tyr Ta (T t) delta
      deltaNonzero dampingNonzero
    rw [reducedTendency_eq_constant_forcing] at dampingForm
    exact dampingForm
  have deviationDerivative : ∀ t ∈ Icc t0 t1,
      HasDerivWithinAt
        (fun s => (T s - equilibriumTemperature p t0 tyr Ta) *
          Real.exp (dampingRate p delta * (s - t0))) 0 (Icc t0 t1) t := by
    intro t ht
    have waterDerivative := solutionODE t ht
    rw [tendencyAtInitialPhase t ht] at waterDerivative
    have exponentialDerivative :
        HasDerivWithinAt (fun s => Real.exp (dampingRate p delta * (s - t0)))
          (Real.exp (dampingRate p delta * (t - t0)) * dampingRate p delta)
          (Icc t0 t1) t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivWithinAt_id t (Icc t0 t1)).sub_const t0).const_mul
          (dampingRate p delta)).exp
    convert (waterDerivative.sub_const
      (equilibriumTemperature p t0 tyr Ta)).mul exponentialDerivative using 1
    ring
  have deviationContinuous : ContinuousOn
      (fun s => (T s - equilibriumTemperature p t0 tyr Ta) *
        Real.exp (dampingRate p delta * (s - t0))) (Icc t0 t1) :=
    fun t ht => (deviationDerivative t ht).continuousWithinAt
  have deviationRightDerivative : ∀ t ∈ Ico t0 t1,
      HasDerivWithinAt
        (fun s => (T s - equilibriumTemperature p t0 tyr Ta) *
          Real.exp (dampingRate p delta * (s - t0))) 0 (Ici t) t := by
    intro t ht
    exact (deviationDerivative t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  have constantDeviation := constant_of_has_deriv_right_zero
    deviationContinuous deviationRightDerivative x xInInterval
  rw [initialCondition] at constantDeviation
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at constantDeviation
  have differenceValue : T x - equilibriumTemperature p t0 tyr Ta =
      (T0 - equilibriumTemperature p t0 tyr Ta) /
        Real.exp (dampingRate p delta * (x - t0)) :=
    (eq_div_iff (Real.exp_ne_zero _)).2 constantDeviation
  rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at differenceValue
  unfold exactConstantSolution
  calc
    T x = equilibriumTemperature p t0 tyr Ta +
        (T x - equilibriumTemperature p t0 tyr Ta) := by ring
    _ = equilibriumTemperature p t0 tyr Ta +
        (T0 - equilibriumTemperature p t0 tyr Ta) *
          Real.exp (-dampingRate p delta * (x - t0)) := by rw [differenceValue]

/-- The departure from equilibrium is exactly the initial departure multiplied
by the exponential damping factor. -/
theorem exactConstantSolution_sub_equilibrium
    (p : ReducedParameters) (tyr Ta delta t0 T0 t : ℝ) :
    exactConstantSolution p tyr Ta delta t0 T0 t -
        equilibriumTemperature p t0 tyr Ta =
      (T0 - equilibriumTemperature p t0 tyr Ta) *
        Real.exp (-dampingRate p delta * (t - t0)) := by
  unfold exactConstantSolution
  ring

/-- In the stable source-sign regime `delta > 0` and `p5 < p4`, the frozen-
coefficient exact solution converges to its equilibrium at infinite time.
This is a mathematical limit of the restricted ODE, not an observational or
calibrated lake-temperature prediction. -/
theorem tendsto_exactConstantSolution_atTop
    (p : ReducedParameters) (tyr Ta delta t0 T0 : ℝ)
    (deltaPositive : 0 < delta) (stableSign : p.p5 < p.p4) :
    Tendsto (exactConstantSolution p tyr Ta delta t0 T0) atTop
      (𝓝 (equilibriumTemperature p t0 tyr Ta)) := by
  have ratePositive : 0 < dampingRate p delta :=
    dampingRate_pos p delta deltaPositive stableSign
  have elapsedTime : Tendsto (fun t : ℝ => t - t0) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right _ (-t0) tendsto_id)
  have exponentToNegInfinity :
      Tendsto (fun t : ℝ => -dampingRate p delta * (t - t0)) atTop atBot :=
    elapsedTime.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr ratePositive)
  have exponentialToZero :
      Tendsto (fun t : ℝ => Real.exp (-dampingRate p delta * (t - t0)))
        atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp exponentToNegInfinity
  change Tendsto (fun t => equilibriumTemperature p t0 tyr Ta +
    (T0 - equilibriumTemperature p t0 tyr Ta) *
      Real.exp (-dampingRate p delta * (t - t0))) atTop
        (𝓝 (equilibriumTemperature p t0 tyr Ta))
  simpa only [mul_zero, add_zero] using (exponentialToZero.const_mul
    (T0 - equilibriumTemperature p t0 tyr Ta)).const_add
      (equilibriumTemperature p t0 tyr Ta)

#print axioms reducedTendency_eq_constant_forcing
#print axioms dampingRate_pos
#print axioms reducedTendency_eq_damping
#print axioms equilibrium_satisfies_reduced_eq6
#print axioms exactConstantSolution_initial
#print axioms exactConstantSolution_hasDerivAt
#print axioms exactConstantSolution_satisfies_reduced_eq6
#print axioms constant_forcing_solution_eq_exact
#print axioms exactConstantSolution_sub_equilibrium
#print axioms tendsto_exactConstantSolution_atTop

end GeoLean.Dynamics.Air2WaterConstantSolution
