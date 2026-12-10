import Mathlib.Tactic

/-!
# Air2Water algebraic reduction and turnover residual

Piccolroaz, Toffolon, and Majone (2013), *A simple lumped model to convert
air temperature into surface water temperature in lakes*, DOI
`10.5194/hess-17-3323-2013`, physical pages 3–4, Eqs. (1)–(7).

The real variables below carry their source units by explicit convention;
they are not dimensionless assertions about arbitrary physical inputs.
`V`, `A`, `D`, and `D_r` use consistent volume, area, and length units.
`H_net` is heat flux per unit area, and `rho * cp * V * dTw` is an energy
rate. Time `t` and year length `t_yr` use the same unit (days in the paper's
solver). Temperatures and `p6`, `p7`, `p8` are in degrees Celsius; `p1`, `p3`
are temperature/time, `p4`, `p5` are inverse time, and `p2` is dimensionless.
In Eq. (1), `c2` has time units and `p2 = c2 / t_yr`; this module does not
resolve the separate Appendix A13 phase-notation issue.

`dTw` denotes the value of the surface-water temperature derivative at one
instant. The main theorem assumes the printed lumped balance Eq. (2), the
Eq. (1) closure, `D = V / A`, `delta = D / D_r`, and the printed parameter
definitions. It proves only the algebraic Eq. (6) reduction. The depth
lemmas separately substitute Eq. (4) or Eq. (5) under its stated branch.
No physical adequacy, calibration, observational accuracy, explicit-Euler
stability, or Euler convergence claim follows.

At turnover, the inverse-minus-direct residual is exactly
`exp(-T_r / p8)`, not zero. The paper's later smallness estimate is therefore
an approximation under its calibration, not an exact continuity identity.
-/

namespace GeoLean.Dynamics.Air2WaterReduction

/- Branch and positive-scale premises remain explicit even when a particular
algebraic or exponential proof does not need to consume them. -/
set_option linter.unusedVariables false

/-- Coefficients in the source heat-flux closure Eq. (1). -/
structure FluxCoefficients where
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ

/-- Reduced coefficients and depth scales in Eqs. (6)–(7). -/
structure ReducedParameters where
  p1 : ℝ
  p2 : ℝ
  p3 : ℝ
  p4 : ℝ
  p5 : ℝ
  p6 : ℝ
  p7 : ℝ
  p8 : ℝ

/-- The source net heat-flux closure, Eq. (1). -/
noncomputable def netHeatFlux (c : FluxCoefficients) (t tyr Ta Tw : ℝ) : ℝ :=
  c.c1 * Real.cos (2 * Real.pi * (t - c.c2) / tyr) + c.c3 +
    c.c4 * (Ta - Tw) + c.c5 * Tw

/-- The right-hand side of the reduced Air2Water equation, Eq. (6). -/
noncomputable def reducedTendency (p : ReducedParameters)
    (t tyr Ta Tw delta : ℝ) : ℝ :=
  (1 / delta) *
    (p.p1 * Real.cos (2 * Real.pi * (t / tyr - p.p2)) + p.p3 +
      p.p4 * (Ta - Tw) + p.p5 * Tw)

/-- Direct-stratification dimensional depth, Eq. (4), with `tauWarm = p6`. -/
noncomputable def directDepth (Dr Tw Tr tauWarm : ℝ) : ℝ :=
  Dr * Real.exp (-(Tw - Tr) / tauWarm)

/-- Inverse-stratification dimensional depth, Eq. (5), including the
source's indirect ice/snow term and its printed `0 °C` reference. -/
noncomputable def inverseDepth (Dr Tw Tr tauCold tauIce : ℝ) : ℝ :=
  Dr * (Real.exp (-(Tr - Tw) / tauCold) +
    Real.exp (-(Tw - 0) / tauIce))

/-- Direct-stratification normalized depth, first branch of Eq. (7). -/
noncomputable def directDelta (Tw Tr p6 : ℝ) : ℝ :=
  Real.exp ((Tr - Tw) / p6)

/-- Inverse-stratification normalized depth, second branch of Eq. (7). -/
noncomputable def inverseDelta (Tw Tr p7 p8 : ℝ) : ℝ :=
  Real.exp ((Tw - Tr) / p7) + Real.exp (-Tw / p8)

/-- The phase conversion used between Eqs. (1) and (6), with `p2 = c2/tyr`. -/
theorem eq1_phase_to_eq6_phase (t c2 tyr : ℝ) (tyrNonzero : tyr ≠ 0) :
    2 * Real.pi * (t - c2) / tyr =
      2 * Real.pi * (t / tyr - c2 / tyr) := by
  field_simp [tyrNonzero]

/-- Eqs. (1)–(3), the normalized-depth definition, and the printed parameter
definitions imply Eq. (6) by algebra. Positive geometry and material
parameters make every physical denominator nonzero; `tyr` is separately
nonzero for the phase conversion. This is a conditional identity for one
instant, not a proof of the heat-balance or closure laws. -/
theorem reduced_eq6_of_eq1_eq2
    (c : FluxCoefficients) (p : ReducedParameters)
    (rho cp V A Dr D delta Hnet dTw t tyr Ta Tw : ℝ)
    (rhoPositive : 0 < rho) (cpPositive : 0 < cp)
    (volumePositive : 0 < V) (areaPositive : 0 < A)
    (referenceDepthPositive : 0 < Dr) (tyrNonzero : tyr ≠ 0)
    (depthDefinition : D = V / A)
    (normalizedDepthDefinition : delta = D / Dr)
    (p1Definition : p.p1 = c.c1 / (rho * cp * Dr))
    (p2Definition : p.p2 = c.c2 / tyr)
    (p3Definition : p.p3 = c.c3 / (rho * cp * Dr))
    (p4Definition : p.p4 = c.c4 / (rho * cp * Dr))
    (p5Definition : p.p5 = c.c5 / (rho * cp * Dr))
    (heatFluxDefinition : Hnet = netHeatFlux c t tyr Ta Tw)
    (heatBalance : rho * cp * V * dTw = Hnet * A) :
    dTw = reducedTendency p t tyr Ta Tw delta := by
  have rhoNonzero : rho ≠ 0 := ne_of_gt rhoPositive
  have cpNonzero : cp ≠ 0 := ne_of_gt cpPositive
  have volumeNonzero : V ≠ 0 := ne_of_gt volumePositive
  have areaNonzero : A ≠ 0 := ne_of_gt areaPositive
  have referenceDepthNonzero : Dr ≠ 0 := ne_of_gt referenceDepthPositive
  have derivativeValue : dTw = Hnet * A / (rho * cp * V) := by
    apply (eq_div_iff
      (mul_ne_zero (mul_ne_zero rhoNonzero cpNonzero) volumeNonzero)).2
    calc
      dTw * (rho * cp * V) = rho * cp * V * dTw := by ring
      _ = Hnet * A := heatBalance
  rw [derivativeValue, heatFluxDefinition, normalizedDepthDefinition,
    depthDefinition]
  unfold netHeatFlux reducedTendency
  rw [p1Definition, p2Definition, p3Definition, p4Definition, p5Definition]
  rw [eq1_phase_to_eq6_phase t c.c2 tyr tyrNonzero]
  field_simp [rhoNonzero, cpNonzero, volumeNonzero, areaNonzero,
    referenceDepthNonzero, tyrNonzero]

/-- Eq. (4) normalizes to the direct branch of Eq. (7). The branch premise
is `Tw ≥ Tr`; positive `Dr` and `p6` are the source-domain assumptions. -/
theorem direct_depth_to_eq7
    (p : ReducedParameters) (Dr D delta Tw Tr : ℝ)
    (referenceDepthPositive : 0 < Dr) (p6Positive : 0 < p.p6)
    (directBranch : Tr ≤ Tw)
    (depthClosure : D = directDepth Dr Tw Tr p.p6)
    (normalizedDepthDefinition : delta = D / Dr) :
    delta = directDelta Tw Tr p.p6 := by
  have exponentIdentity : -(Tw - Tr) / p.p6 = (Tr - Tw) / p.p6 := by ring
  rw [normalizedDepthDefinition, depthClosure]
  unfold directDepth directDelta
  rw [exponentIdentity]
  field_simp [ne_of_gt referenceDepthPositive]

/-- Eq. (5) normalizes to the inverse branch of Eq. (7), preserving both
exponentials. The branch premise is `Tw < Tr`; `p7` and `p8` are positive. -/
theorem inverse_depth_to_eq7
    (p : ReducedParameters) (Dr D delta Tw Tr : ℝ)
    (referenceDepthPositive : 0 < Dr) (p7Positive : 0 < p.p7)
    (p8Positive : 0 < p.p8) (inverseBranch : Tw < Tr)
    (depthClosure : D = inverseDepth Dr Tw Tr p.p7 p.p8)
    (normalizedDepthDefinition : delta = D / Dr) :
    delta = inverseDelta Tw Tr p.p7 p.p8 := by
  have coldExponentIdentity : -(Tr - Tw) / p.p7 = (Tw - Tr) / p.p7 := by ring
  have iceExponentIdentity : -(Tw - 0) / p.p8 = -Tw / p.p8 := by ring
  rw [normalizedDepthDefinition, depthClosure]
  unfold inverseDepth inverseDelta
  rw [coldExponentIdentity, iceExponentIdentity]
  field_simp [ne_of_gt referenceDepthPositive]

/-- The Eq. (1)–(3) reduction specialized to the direct-stratification depth
closure Eq. (4), yielding Eq. (6) with the first Eq. (7) branch. -/
theorem direct_eq6_eq7_of_eq1_eq2
    (c : FluxCoefficients) (p : ReducedParameters)
    (rho cp V A Dr D delta Hnet dTw t tyr Ta Tw Tr : ℝ)
    (rhoPositive : 0 < rho) (cpPositive : 0 < cp)
    (volumePositive : 0 < V) (areaPositive : 0 < A)
    (referenceDepthPositive : 0 < Dr) (p6Positive : 0 < p.p6)
    (tyrNonzero : tyr ≠ 0) (directBranch : Tr ≤ Tw)
    (depthDefinition : D = V / A)
    (depthClosure : D = directDepth Dr Tw Tr p.p6)
    (normalizedDepthDefinition : delta = D / Dr)
    (p1Definition : p.p1 = c.c1 / (rho * cp * Dr))
    (p2Definition : p.p2 = c.c2 / tyr)
    (p3Definition : p.p3 = c.c3 / (rho * cp * Dr))
    (p4Definition : p.p4 = c.c4 / (rho * cp * Dr))
    (p5Definition : p.p5 = c.c5 / (rho * cp * Dr))
    (heatFluxDefinition : Hnet = netHeatFlux c t tyr Ta Tw)
    (heatBalance : rho * cp * V * dTw = Hnet * A) :
    dTw = reducedTendency p t tyr Ta Tw (directDelta Tw Tr p.p6) := by
  have directNormalization : delta = directDelta Tw Tr p.p6 :=
    direct_depth_to_eq7 p Dr D delta Tw Tr referenceDepthPositive p6Positive
      directBranch depthClosure normalizedDepthDefinition
  rw [← directNormalization]
  exact reduced_eq6_of_eq1_eq2 c p rho cp V A Dr D delta Hnet dTw t tyr Ta Tw
    rhoPositive cpPositive volumePositive areaPositive referenceDepthPositive
    tyrNonzero depthDefinition normalizedDepthDefinition p1Definition
    p2Definition p3Definition p4Definition p5Definition heatFluxDefinition
    heatBalance

/-- The Eq. (1)–(3) reduction specialized to the inverse-stratification depth
closure Eq. (5), yielding Eq. (6) with the second Eq. (7) branch. -/
theorem inverse_eq6_eq7_of_eq1_eq2
    (c : FluxCoefficients) (p : ReducedParameters)
    (rho cp V A Dr D delta Hnet dTw t tyr Ta Tw Tr : ℝ)
    (rhoPositive : 0 < rho) (cpPositive : 0 < cp)
    (volumePositive : 0 < V) (areaPositive : 0 < A)
    (referenceDepthPositive : 0 < Dr) (p7Positive : 0 < p.p7)
    (p8Positive : 0 < p.p8) (tyrNonzero : tyr ≠ 0)
    (inverseBranch : Tw < Tr)
    (depthDefinition : D = V / A)
    (depthClosure : D = inverseDepth Dr Tw Tr p.p7 p.p8)
    (normalizedDepthDefinition : delta = D / Dr)
    (p1Definition : p.p1 = c.c1 / (rho * cp * Dr))
    (p2Definition : p.p2 = c.c2 / tyr)
    (p3Definition : p.p3 = c.c3 / (rho * cp * Dr))
    (p4Definition : p.p4 = c.c4 / (rho * cp * Dr))
    (p5Definition : p.p5 = c.c5 / (rho * cp * Dr))
    (heatFluxDefinition : Hnet = netHeatFlux c t tyr Ta Tw)
    (heatBalance : rho * cp * V * dTw = Hnet * A) :
    dTw = reducedTendency p t tyr Ta Tw (inverseDelta Tw Tr p.p7 p.p8) := by
  have inverseNormalization : delta = inverseDelta Tw Tr p.p7 p.p8 :=
    inverse_depth_to_eq7 p Dr D delta Tw Tr referenceDepthPositive p7Positive
      p8Positive inverseBranch depthClosure normalizedDepthDefinition
  rw [← inverseNormalization]
  exact reduced_eq6_of_eq1_eq2 c p rho cp V A Dr D delta Hnet dTw t tyr Ta Tw
    rhoPositive cpPositive volumePositive areaPositive referenceDepthPositive
    tyrNonzero depthDefinition normalizedDepthDefinition p1Definition
    p2Definition p3Definition p4Definition p5Definition heatFluxDefinition
    heatBalance

/-- Exponential positivity gives strictly positive normalized depth on the
stated direct branch. -/
theorem direct_delta_positive
    (p : ReducedParameters) (Tw Tr : ℝ)
    (p6Positive : 0 < p.p6) (directBranch : Tr ≤ Tw) :
    0 < directDelta Tw Tr p.p6 := by
  exact Real.exp_pos _

/-- Both exponentials are positive, so their sum is strictly positive on the
stated inverse branch. -/
theorem inverse_delta_positive
    (p : ReducedParameters) (Tw Tr : ℝ)
    (p7Positive : 0 < p.p7) (p8Positive : 0 < p.p8)
    (inverseBranch : Tw < Tr) :
    0 < inverseDelta Tw Tr p.p7 p.p8 := by
  exact add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- The direct branch at turnover is exactly one. -/
theorem direct_delta_at_turnover
    (p : ReducedParameters) (Tr : ℝ) (p6Positive : 0 < p.p6) :
    directDelta Tr Tr p.p6 = 1 := by
  simp [directDelta]

/-- The inverse branch's value at the turnover endpoint is one plus the ice
exponential; interpreted as its left limit, it need not equal the direct value. -/
theorem inverse_delta_at_turnover
    (p : ReducedParameters) (Tr : ℝ)
    (p7Positive : 0 < p.p7) (p8Positive : 0 < p.p8) :
    inverseDelta Tr Tr p.p7 p.p8 = 1 + Real.exp (-Tr / p.p8) := by
  simp [inverseDelta]

/-- Exact inverse-minus-direct turnover transition residual. It is the source
ice exponential, not zero and not an Euler error term. -/
theorem turnover_transition_residual
    (p : ReducedParameters) (Tr : ℝ)
    (p6Positive : 0 < p.p6) (p7Positive : 0 < p.p7)
    (p8Positive : 0 < p.p8) :
    inverseDelta Tr Tr p.p7 p.p8 - directDelta Tr Tr p.p6 =
      Real.exp (-Tr / p.p8) := by
  simp [inverseDelta, directDelta]

/-- The turnover residual is nonzero for every finite real `Tr/p8`; no exact
continuity premise may be silently introduced. -/
theorem turnover_residual_ne_zero
    (p : ReducedParameters) (Tr : ℝ)
    (p6Positive : 0 < p.p6) (p7Positive : 0 < p.p7)
    (p8Positive : 0 < p.p8) :
    inverseDelta Tr Tr p.p7 p.p8 - directDelta Tr Tr p.p6 ≠ 0 := by
  rw [turnover_transition_residual p Tr p6Positive p7Positive p8Positive]
  exact Real.exp_ne_zero _

#print axioms eq1_phase_to_eq6_phase
#print axioms reduced_eq6_of_eq1_eq2
#print axioms direct_depth_to_eq7
#print axioms inverse_depth_to_eq7
#print axioms direct_eq6_eq7_of_eq1_eq2
#print axioms inverse_eq6_eq7_of_eq1_eq2
#print axioms direct_delta_positive
#print axioms inverse_delta_positive
#print axioms direct_delta_at_turnover
#print axioms inverse_delta_at_turnover
#print axioms turnover_transition_residual
#print axioms turnover_residual_ne_zero

end GeoLean.Dynamics.Air2WaterReduction
