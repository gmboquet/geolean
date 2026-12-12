import GeoLean.Dynamics.LogisticCurve

/-!
# Yang et al. (2017): bounded dynamic-subsidence forward algebra

Source: Zefa Yang et al., *Deriving Dynamic Subsidence of Coal Mining Areas
Using InSAR and Logistic Model*, Remote Sensing 9(2), 125 (2017), DOI
`10.3390/rs9020125`.  Publisher PDF SHA-256:
`74731b6a00dbc1dc047f896d183c5a8e5ebed536c9f250f68d601eb9427fbdd0`.
All seven numbered equations were visually checked on physical pages 3--5.

This module preserves the printed one-main-phase logistic closure and its
pixel-wise forward observation formulas.  Lengths, displacement, DEM error,
wavelength, range, and baselines use coherent real-valued units; time uses
days, `b` uses inverse days, phase uses radians, and `a` is dimensionless.
Subsidence signs are retained.  Approximate phase relations are represented
by explicit error terms, not promoted to exact physical equalities.

The module does not formalize residual-phase error bounds, vertical
projection error, multiple-panel behavior, parameter identification,
optimization, stochastic controls, raw arrays, software execution, numerical
replay, or validation.  In particular, the source's `m > 4` parameter-count
statement is deliberately absent from the proved interface.

Equation (6) prints a double equals sign.  Its Lean formula preserves the
right-hand side exactly; the comment records the printed punctuation without
assigning it a second mathematical meaning.
-/

namespace GeoLean.Geophysics.Yang2017MiningSubsidence

open GeoLean.Dynamics.LogisticCurve

noncomputable section

/-- Ordered epochs `t0, ..., tn`; no regular spacing is assumed. -/
def OrderedEpochs (epochs : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → epochs k < epochs (k + 1)

/-! ## Equation (1): one-main-phase logistic closure -/

/-- Printed equation (1), with signed vertical subsidence. -/
def dynamicSubsidence (W0 a b t : ℝ) : ℝ :=
  logisticCurve W0 a b t

/-- The prose claim `W(t0 = 0) = 0`, expressed using the printed formula. -/
def printedZeroInitialClaim (W0 a b : ℝ) : Prop :=
  dynamicSubsidence W0 a b 0 = 0

theorem equation1_dynamicSubsidence (W0 a b t : ℝ) :
    dynamicSubsidence W0 a b t = W0 / (1 + a * Real.exp (-b * t)) :=
  rfl

/-- Exact initial value from equation (1), not the prose paraphrase. -/
theorem equation1_initial_value (W0 a b : ℝ) :
    dynamicSubsidence W0 a b 0 = W0 / (1 + a) :=
  logisticCurve_at_zero W0 a b

/-- Proved discrepancy between the zero-initial-value prose and equation (1). -/
theorem equation1_prose_initial_value_discrepancy {W0 a b : ℝ}
    (hW0 : W0 ≠ 0) (hdenom : 1 + a ≠ 0) :
    ¬ printedZeroInitialClaim W0 a b := by
  unfold printedZeroInitialClaim
  exact logisticCurve_at_zero_ne_zero hW0 hdenom

/-- The inverse-day/day rescaling leaves equation (1) invariant. -/
theorem equation1_time_rescale (W0 a b t s : ℝ) (hs : s ≠ 0) :
    dynamicSubsidence W0 a (b / s) (s * t) = dynamicSubsidence W0 a b t :=
  logisticCurve_time_rescale W0 a b t s hs

/-! ## Equation (2): approximate phase composition with explicit error -/

/-- Difference between observed phase and the five printed phase components.
A bound on this error is outside the reviewed forward algebra. -/
def phaseDecompositionError
    (phaseObs phaseDef phaseTopo phaseOrbit phaseAtm phaseNoise : ℝ) : ℝ :=
  phaseObs - (phaseDef + phaseTopo + phaseOrbit + phaseAtm + phaseNoise)

/-- Exact algebraic restatement of approximate equation (2), with its error
retained explicitly. -/
theorem equation2_phase_balance
    (phaseObs phaseDef phaseTopo phaseOrbit phaseAtm phaseNoise : ℝ) :
    phaseObs = phaseDef + phaseTopo + phaseOrbit + phaseAtm + phaseNoise +
      phaseDecompositionError phaseObs phaseDef phaseTopo phaseOrbit phaseAtm phaseNoise := by
  unfold phaseDecompositionError
  ring

/-! ## Equation (3): deformation, topography, and residual phase -/

/-- Deformation-phase coefficient in equation (3). -/
def deformationPhase (lambda dLOS_A dLOS_B : ℝ) : ℝ :=
  (4 * Real.pi / lambda) * (dLOS_B - dLOS_A)

/-- Topographic-error phase coefficient in equation (3). -/
def topographicPhase (lambda Bperp deltaH r theta : ℝ) : ℝ :=
  (4 * Real.pi / lambda) * (Bperp * deltaH / (r * Real.sin theta))

/-- Right-hand observation model printed in equation (3). -/
def modeledPhaseObservation
    (lambda dLOS_A dLOS_B Bperp deltaH r theta phaseResidual : ℝ) : ℝ :=
  deformationPhase lambda dLOS_A dLOS_B +
    topographicPhase lambda Bperp deltaH r theta + phaseResidual

/-- Difference between observed phase and the equation (3) forward model. -/
def phaseObservationModelError
    (phaseObs lambda dLOS_A dLOS_B Bperp deltaH r theta phaseResidual : ℝ) : ℝ :=
  phaseObs - modeledPhaseObservation lambda dLOS_A dLOS_B Bperp deltaH r theta phaseResidual

theorem equation3_modeledPhaseObservation
    (lambda dLOS_A dLOS_B Bperp deltaH r theta phaseResidual : ℝ) :
    modeledPhaseObservation lambda dLOS_A dLOS_B Bperp deltaH r theta phaseResidual =
      (4 * Real.pi / lambda) * (dLOS_B - dLOS_A) +
        (4 * Real.pi / lambda) * (Bperp * deltaH / (r * Real.sin theta)) +
          phaseResidual :=
  rfl

/-- Exact algebraic restatement of approximate equation (3), retaining its
model error rather than asserting observational accuracy. -/
theorem equation3_observation_balance
    (phaseObs lambda dLOS_A dLOS_B Bperp deltaH r theta phaseResidual : ℝ) :
    phaseObs = modeledPhaseObservation lambda dLOS_A dLOS_B Bperp deltaH r theta phaseResidual +
      phaseObservationModelError phaseObs lambda dLOS_A dLOS_B Bperp deltaH r theta phaseResidual := by
  unfold phaseObservationModelError
  ring

/-- Coherent rescaling of wavelength and both LOS displacements leaves the
phase coefficient unchanged. -/
theorem deformationPhase_coherent_rescale
    (lambda dLOS_A dLOS_B s : ℝ) (hlambda : lambda ≠ 0) (hs : s ≠ 0) :
    deformationPhase (s * lambda) (s * dLOS_A) (s * dLOS_B) =
      deformationPhase lambda dLOS_A dLOS_B := by
  unfold deformationPhase
  field_simp [hlambda, hs]

/-! ## Equation (4): phase-to-displacement observation identity -/

/-- Printed phase-to-displacement conversion. -/
def phaseToDisplacement (lambda phaseObs : ℝ) : ℝ :=
  phaseObs * lambda / (4 * Real.pi)

/-- Printed topographic-error displacement term. -/
def topographicDisplacement (Bperp deltaH r theta : ℝ) : ℝ :=
  Bperp * deltaH / (r * Real.sin theta)

/-- Residual phase expressed in displacement units. -/
def residualPhaseDisplacement (lambda phaseResidual : ℝ) : ℝ :=
  phaseResidual * lambda / (4 * Real.pi)

/-- Equation (4) follows from its explicit phase premise and `lambda ≠ 0`.
The premises on range and incidence keep the printed topographic quotient
well-defined; no residual smallness is assumed here. -/
theorem equation4_observation_identity
    (lambda phaseObs dLOS_A dLOS_B Bperp deltaH r theta phaseResidual : ℝ)
    (hlambda : lambda ≠ 0) (hr : r ≠ 0) (hsin : Real.sin theta ≠ 0)
    (hphase : phaseObs =
      (4 * Real.pi / lambda) * (dLOS_B - dLOS_A) +
        (4 * Real.pi / lambda) * (Bperp * deltaH / (r * Real.sin theta)) +
          phaseResidual) :
    phaseToDisplacement lambda phaseObs =
      (dLOS_B - dLOS_A) + topographicDisplacement Bperp deltaH r theta +
        residualPhaseDisplacement lambda phaseResidual := by
  unfold phaseToDisplacement topographicDisplacement residualPhaseDisplacement
  rw [hphase]
  field_simp [hlambda, hr, hsin, Real.pi_ne_zero]

/-- Coherent length rescaling scales the topographic displacement by the
same factor: baseline times DEM error divided by range has length dimension. -/
theorem topographicDisplacement_coherent_rescale
    (Bperp deltaH r theta s : ℝ) (hr : r ≠ 0)
    (hsin : Real.sin theta ≠ 0) (hs : s ≠ 0) :
    topographicDisplacement (s * Bperp) (s * deltaH) (s * r) theta =
      s * topographicDisplacement Bperp deltaH r theta := by
  unfold topographicDisplacement
  field_simp [hr, hsin, hs]

/-! ## Equation (5): vertical/LOS projection with explicit cosine premises -/

/-- Source-supported vertical-to-LOS model, with no asserted projection error. -/
def losFromVertical (W theta : ℝ) : ℝ :=
  W * Real.cos theta

/-- Algebraic inverse of `losFromVertical`, used only with nonzero cosine. -/
def verticalFromLOS (dLOS theta : ℝ) : ℝ :=
  dLOS / Real.cos theta

/-- Printed equation (5): logistic vertical subsidence projected to LOS. -/
def logisticLOS (W0 a b t theta : ℝ) : ℝ :=
  losFromVertical (dynamicSubsidence W0 a b t) theta

theorem equation5_projection (W0 a b t theta : ℝ) :
    logisticLOS W0 a b t theta =
      (W0 / (1 + a * Real.exp (-b * t))) * Real.cos theta :=
  rfl

/-- The vertical/LOS inverse identity requires an explicit nonzero cosine. -/
theorem verticalFromLOS_losFromVertical (W theta : ℝ)
    (hcos : Real.cos theta ≠ 0) :
    verticalFromLOS (losFromVertical W theta) theta = W := by
  unfold verticalFromLOS losFromVertical
  field_simp [hcos]

/-- The complementary projection identity also requires nonzero cosine. -/
theorem losFromVertical_verticalFromLOS (dLOS theta : ℝ)
    (hcos : Real.cos theta ≠ 0) :
    losFromVertical (verticalFromLOS dLOS theta) theta = dLOS := by
  unfold verticalFromLOS losFromVertical
  field_simp [hcos]

theorem equation5_initial_value (W0 a b theta : ℝ) :
    logisticLOS W0 a b 0 theta = (W0 / (1 + a)) * Real.cos theta := by
  unfold logisticLOS losFromVertical
  rw [equation1_initial_value]

/-- The printed zero LOS initial claim is also inconsistent under nonzero
final subsidence, denominator, and cosine. -/
theorem equation5_zero_initial_discrepancy {W0 a b theta : ℝ}
    (hW0 : W0 ≠ 0) (hdenom : 1 + a ≠ 0) (hcos : Real.cos theta ≠ 0) :
    logisticLOS W0 a b 0 theta ≠ 0 := by
  rw [equation5_initial_value]
  exact mul_ne_zero (div_ne_zero hW0 hdenom) hcos

/-! ## Equation (6): pair model after explicit residual neglect -/

/-- Right-hand side of equation (6), using `tA' = tA - t0` and
`tB' = tB - t0`. -/
def pairObservationModel
    (W0 a b deltaH theta Bperp r t0 tA tB : ℝ) : ℝ :=
  (shiftedLogisticCurve W0 a b t0 tB - shiftedLogisticCurve W0 a b t0 tA) *
      Real.cos theta + topographicDisplacement Bperp deltaH r theta

theorem equation6_pairObservationModel
    (W0 a b deltaH theta Bperp r t0 tA tB : ℝ) :
    pairObservationModel W0 a b deltaH theta Bperp r t0 tA tB =
      ((W0 / (1 + a * Real.exp (-b * (tB - t0)))) -
        (W0 / (1 + a * Real.exp (-b * (tA - t0))))) * Real.cos theta +
          (Bperp / (r * Real.sin theta)) * deltaH := by
  unfold pairObservationModel shiftedLogisticCurve logisticCurve logisticDenominator
    topographicDisplacement
  ring

/-- Forward identity for equation (6).  The residual-displacement premise is
explicitly zero; equation (4) alone does not justify dropping it. -/
theorem equation6_neglected_residual_identity
    (dobs phaseObs lambda W0 a b deltaH theta Bperp r t0 tA tB phaseResidual : ℝ)
    (hlambda : lambda ≠ 0) (hr : r ≠ 0) (hsin : Real.sin theta ≠ 0)
    (hdobs : dobs = phaseToDisplacement lambda phaseObs)
    (hphase : phaseObs =
      (4 * Real.pi / lambda) *
          (logisticLOS W0 a b (tB - t0) theta - logisticLOS W0 a b (tA - t0) theta) +
        (4 * Real.pi / lambda) * (Bperp * deltaH / (r * Real.sin theta)) +
          phaseResidual)
    (hres : residualPhaseDisplacement lambda phaseResidual = 0) :
    dobs = pairObservationModel W0 a b deltaH theta Bperp r t0 tA tB := by
  have h4 := equation4_observation_identity lambda phaseObs
    (logisticLOS W0 a b (tA - t0) theta) (logisticLOS W0 a b (tB - t0) theta)
    Bperp deltaH r theta phaseResidual hlambda hr hsin hphase
  rw [hdobs, h4, hres]
  unfold pairObservationModel logisticLOS losFromVertical shiftedLogisticCurve
    dynamicSubsidence topographicDisplacement
  ring

/-! ## Equation (7): independent pixel-wise trajectories -/

/-- Printed equation (7).  Pixel indices select independent parameters; no
spatial differential operator or spatial boundary condition is introduced. -/
def pixelDynamicSubsidence
    (W0 a b : ℕ → ℕ → ℝ) (t0 tk : ℝ) (i j : ℕ) : ℝ :=
  shiftedLogisticCurve (W0 i j) (a i j) (b i j) t0 tk

theorem equation7_pixelDynamicSubsidence
    (W0 a b : ℕ → ℕ → ℝ) (t0 tk : ℝ) (i j : ℕ) :
    pixelDynamicSubsidence W0 a b t0 tk i j =
      W0 i j / (1 + a i j * Real.exp (-(b i j) * (tk - t0))) :=
  rfl

theorem equation7_initial_value
    (W0 a b : ℕ → ℕ → ℝ) (t0 : ℝ) (i j : ℕ) :
    pixelDynamicSubsidence W0 a b t0 t0 i j = W0 i j / (1 + a i j) :=
  shiftedLogisticCurve_at_origin (W0 i j) (a i j) (b i j) t0

/-- Pixel-wise form of the initial-value discrepancy at `k = 0`. -/
theorem equation7_zero_initial_discrepancy
    {W0 a b : ℕ → ℕ → ℝ} {t0 : ℝ} {i j : ℕ}
    (hW0 : W0 i j ≠ 0) (hdenom : 1 + a i j ≠ 0) :
    pixelDynamicSubsidence W0 a b t0 t0 i j ≠ 0 := by
  rw [equation7_initial_value]
  exact div_ne_zero hW0 hdenom

/-! ## Printed simulation values and concrete nonvacuity witnesses -/

/-- Exact printed simulation value `W0 = -1.10 m`. -/
def printedSimulationW0 : ℝ := -11 / 10

/-- Exact printed dimensionless simulation value `a = 3998`. -/
def printedSimulationA : ℝ := 3998

/-- Exact printed simulation rate `b = 0.041 day⁻¹`. -/
def printedSimulationB : ℝ := 41 / 1000

theorem printedSimulation_initial_denominator_ne_zero :
    1 + printedSimulationA ≠ 0 := by
  norm_num [printedSimulationA]

/-- Exact nonzero initial value for the printed simulation parameters. -/
theorem printedSimulation_initial_value :
    dynamicSubsidence printedSimulationW0 printedSimulationA printedSimulationB 0 =
      -11 / 39990 := by
  rw [equation1_initial_value]
  norm_num [printedSimulationW0, printedSimulationA]

/-- The printed simulation supplies a concrete instance of the discrepancy,
not merely a hypothetical parameter choice. -/
theorem printedSimulation_prose_discrepancy :
    ¬ printedZeroInitialClaim printedSimulationW0 printedSimulationA printedSimulationB := by
  apply equation1_prose_initial_value_discrepancy
  · norm_num [printedSimulationW0]
  · exact printedSimulation_initial_denominator_ne_zero

/-- Zero incidence is a concrete admissible algebraic projection witness. -/
theorem zero_incidence_cos_ne_zero : Real.cos 0 ≠ 0 := by
  norm_num

/-- Concrete vertical/LOS round trip at zero incidence. -/
theorem zero_incidence_projection_roundtrip :
    verticalFromLOS (losFromVertical printedSimulationW0 0) 0 = printedSimulationW0 :=
  verticalFromLOS_losFromVertical printedSimulationW0 0 zero_incidence_cos_ne_zero

/-- Zero residual phase gives zero residual displacement for every wavelength. -/
theorem zero_residualPhaseDisplacement (lambda : ℝ) :
    residualPhaseDisplacement lambda 0 = 0 := by
  simp [residualPhaseDisplacement]

end

end GeoLean.Geophysics.Yang2017MiningSubsidence
