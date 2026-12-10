import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Dual-site adsorption thermodynamic reductions

Hu, Zhang, Liu, and Thaika, *A developed dual-site Langmuir model to represent
the high-pressure methane adsorption and thermodynamic parameters in shale*,
International Journal of Coal Science & Technology 10, article 59 (2023), DOI
`10.1007/s40789-023-00629-x`; original PDF SHA-256
`8b491d150a85fad7a27436ea46b6e5c91eecde82e3426f131bca9256ba5d058a`.
The source anchors are physical pages 6--7, Eqs. (11)--(16) and (23), and
physical page 13, Eqs. (24)--(25).

This module proves only bounded algebraic and calculus consequences. The heat
sign convention is always `Q_st = -ΔH_ads`. In Eqs. (11)--(16), `V_a` and `V_g`
are molar volumes, not the adsorbed-phase volume of Eq. (1). `MolarDensity` and
`MassDensity` are deliberately different types with no coercions: the `ρ` in
Eqs. (14) and (24) is molar gas density, whereas the `ρ_b` of Eq. (8) is mass
density.

Eq. (23) is proved only after defining its printed `ΔH_S` to be the positive
constant ideal-gas isosteric heat on the whole positive-temperature interval
along one fixed-absolute-loading pressure path. The theorem does not identify
`ΔH_S` with the usually negative adsorption enthalpy `ΔH_ads`.

Eq. (25) is obtained by differentiating a locally constant fixed-excess-loading
composition. At a local pressure maximum with nonzero temperature partial, no
differentiable fixed-excess pressure path can exist. The formal Lean quotient
is separately shown to be zero at a zero denominator; it is not an infinite or
finite physical derivative.

No statement adopts source Eq. (21), resolves the Eq. (7) temperature-sign
conflict, certifies fitted values, or proves the complete paper theory.
-/

namespace GeoLean.Dynamics.DualSiteThermodynamicReductions

open Filter Set
open scoped Topology

/- Positive pressure and temperature remain explicit source-domain premises,
including in algebraic corollaries whose proofs do not consume every premise. -/
set_option linter.unusedVariables false

/-- Molar density, used for bulk gas in Eqs. (14) and (24). -/
structure MolarDensity where
  value : ℝ

/-- Mass density, a separate convention used by the gravimetric Eq. (8). -/
structure MassDensity where
  value : ℝ

/-- Eq. (11) clears its nonzero molar-volume denominator. The fixed-loading
Clausius--Clapeyron relation is a premise, not a theorem of phase equilibrium. -/
theorem eq11_fixedAbsoluteLoading_entropy_balance
    (sa sg dPdT va vg : ℝ) (molarVolumeGapNonzero : va - vg ≠ 0)
    (clausiusClapeyron : dPdT = (sa - sg) / (va - vg)) :
    dPdT * (va - vg) = sa - sg := by
  rw [clausiusClapeyron]
  field_simp [molarVolumeGapNonzero]

/-- Eq. (12), with `ΔS_ads = sa - sg` made explicit. -/
theorem eq12_adsorption_entropy
    (deltaSads sa sg dPdT va vg : ℝ) (molarVolumeGapNonzero : va - vg ≠ 0)
    (entropyDefinition : deltaSads = sa - sg)
    (clausiusClapeyron : dPdT = (sa - sg) / (va - vg)) :
    deltaSads = dPdT * (va - vg) := by
  rw [entropyDefinition]
  exact (eq11_fixedAbsoluteLoading_entropy_balance sa sg dPdT va vg
    molarVolumeGapNonzero clausiusClapeyron).symm

/-- Eq. (13): real gas with retained adsorbed-phase molar volume. The source
relations `Q_st = -ΔH_ads` and `ΔH_ads = T ΔS_ads` are explicit premises. -/
theorem eq13_realGas_nonzeroAdsorbedMolarVolume
    (P T qst deltaHads deltaSads sa sg dPdT va vg : ℝ)
    (pressurePositive : 0 < P) (temperaturePositive : 0 < T)
    (molarVolumeGapNonzero : va - vg ≠ 0)
    (heatSign : qst = -deltaHads) (enthalpyEntropy : deltaHads = T * deltaSads)
    (entropyDefinition : deltaSads = sa - sg)
    (clausiusClapeyron : dPdT = (sa - sg) / (va - vg)) :
    qst = -T * dPdT * (va - vg) := by
  have entropy := eq12_adsorption_entropy deltaSads sa sg dPdT va vg
    molarVolumeGapNonzero entropyDefinition clausiusClapeyron
  rw [heatSign, enthalpyEntropy, entropy]
  ring

/-- Eq. (14): the real-gas, negligible-`V_a` reduction of Eq. (13). Positive
molar gas density makes `ρ⁻¹` a genuine nonzero molar volume. -/
theorem eq14_realGas_zeroAdsorbedMolarVolume
    (P T qst dPdT va vg : ℝ) (rho : MolarDensity)
    (pressurePositive : 0 < P) (temperaturePositive : 0 < T)
    (molarDensityPositive : 0 < rho.value) (molarVolumeGapNonzero : va - vg ≠ 0)
    (eq13Heat : qst = -T * dPdT * (va - vg))
    (vaZero : va = 0) (realGasMolarVolume : vg = (rho.value)⁻¹) :
    qst = T * dPdT * (rho.value)⁻¹ := by
  rw [eq13Heat, vaZero, realGasMolarVolume]
  ring

/-- Eq. (15): ideal gas and negligible adsorbed-phase molar volume. -/
theorem eq15_idealGas_zeroAdsorbedMolarVolume
    (P T R qst dPdT va vg : ℝ)
    (pressurePositive : 0 < P) (temperaturePositive : 0 < T) (gasConstantPositive : 0 < R)
    (molarVolumeGapNonzero : va - vg ≠ 0)
    (eq13Heat : qst = -T * dPdT * (va - vg))
    (vaZero : va = 0) (idealGasMolarVolume : vg = R * T / P) :
    qst = T * dPdT * (R * T / P) := by
  rw [eq13Heat, vaZero, idealGasMolarVolume]
  ring

/-- Eq. (16): ideal gas with nonzero adsorbed-phase molar volume retained. -/
theorem eq16_idealGas_nonzeroAdsorbedMolarVolume
    (P T R qst dPdT va vg : ℝ)
    (pressurePositive : 0 < P) (temperaturePositive : 0 < T) (gasConstantPositive : 0 < R)
    (molarVolumeGapNonzero : va - vg ≠ 0)
    (eq13Heat : qst = -T * dPdT * (va - vg))
    (idealGasMolarVolume : vg = R * T / P) :
    qst = T * dPdT * (R * T / P - va) := by
  rw [eq13Heat, idealGasMolarVolume]
  ring

/-- The real-gas excess-heat convention of Eq. (24). This is a definition at
fixed excess loading, not a derivation from the absolute-loading Eq. (13). -/
noncomputable def isostericExcessHeat (T dPdT : ℝ) (rho : MolarDensity) : ℝ :=
  T * dPdT * (rho.value)⁻¹

/-- Eq. (24) unfolds to the stated real-gas expression under its positive
pressure, temperature and molar-density domain. -/
theorem eq24_excessHeat_definition
    (P T dPdT : ℝ) (rho : MolarDensity)
    (pressurePositive : 0 < P) (temperaturePositive : 0 < T)
    (molarDensityPositive : 0 < rho.value) :
    isostericExcessHeat T dPdT rho = T * dPdT * (rho.value)⁻¹ := rfl

/-- Pressure-coordinate partial of the Fréchet derivative of excess loading. -/
def excessPressurePartial (jacobian : (ℝ × ℝ) →L[ℝ] ℝ) : ℝ :=
  jacobian (1, 0)

/-- Temperature-coordinate partial of the Fréchet derivative of excess loading. -/
def excessTemperaturePartial (jacobian : (ℝ × ℝ) →L[ℝ] ℝ) : ℝ :=
  jacobian (0, 1)

/-- Evaluating the two-variable derivative along `(P', 1)` gives the fixed-
loading total-derivative balance `n_P P' + n_T`. -/
theorem excess_jacobian_path
    (jacobian : (ℝ × ℝ) →L[ℝ] ℝ) (pressureSlope : ℝ) :
    jacobian (pressureSlope, 1) =
      excessPressurePartial jacobian * pressureSlope + excessTemperaturePartial jacobian := by
  have decomposition : (pressureSlope, (1 : ℝ)) =
      pressureSlope • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    apply Prod.ext <;> simp
  rw [decomposition, map_add, map_smul]
  simp [excessPressurePartial, excessTemperaturePartial, mul_comm]

/-- The total derivative along any differentiable fixed-excess-loading path is
zero. The local equality, rather than a pointwise value alone, is essential. -/
theorem fixedExcessLoading_derivative_balance
    (excessAdsorption : ℝ × ℝ → ℝ) (jacobian : (ℝ × ℝ) →L[ℝ] ℝ)
    (pressureAtFixedExcess : ℝ → ℝ) (T₀ fixedExcess pressureSlope : ℝ)
    (excessDifferentiable : HasFDerivAt excessAdsorption jacobian
      (pressureAtFixedExcess T₀, T₀))
    (pressureDerivative : HasDerivAt pressureAtFixedExcess pressureSlope T₀)
    (fixedLoading : (fun T => excessAdsorption (pressureAtFixedExcess T, T)) =ᶠ[𝓝 T₀]
      fun _ => fixedExcess) :
    excessPressurePartial jacobian * pressureSlope + excessTemperaturePartial jacobian = 0 := by
  have pathDerivative : HasDerivAt (fun T => (pressureAtFixedExcess T, T))
      (pressureSlope, 1) T₀ := pressureDerivative.prodMk (hasDerivAt_id T₀)
  have composedDerivative : HasDerivAt
      (fun T => excessAdsorption (pressureAtFixedExcess T, T))
      (jacobian (pressureSlope, 1)) T₀ := by
    simpa only [Function.comp_def] using
      excessDifferentiable.comp_hasDerivAt
        (f := fun T => (pressureAtFixedExcess T, T)) T₀ pathDerivative
  have constantDerivative : HasDerivAt
      (fun T => excessAdsorption (pressureAtFixedExcess T, T)) 0 T₀ :=
    (hasDerivAt_const T₀ fixedExcess).congr_of_eventuallyEq fixedLoading
  have balance := composedDerivative.unique constantDerivative
  rw [excess_jacobian_path] at balance
  exact balance

/-- Eq. (25) away from a stationary pressure slice. The derivative is the
negative temperature partial divided by the nonzero pressure partial. -/
theorem eq25_fixedExcessLoading_implicit_derivative
    (excessAdsorption : ℝ × ℝ → ℝ) (jacobian : (ℝ × ℝ) →L[ℝ] ℝ)
    (pressureAtFixedExcess : ℝ → ℝ) (T₀ fixedExcess pressureSlope : ℝ)
    (pressurePositive : 0 < pressureAtFixedExcess T₀) (temperaturePositive : 0 < T₀)
    (excessDifferentiable : HasFDerivAt excessAdsorption jacobian
      (pressureAtFixedExcess T₀, T₀))
    (pressureDerivative : HasDerivAt pressureAtFixedExcess pressureSlope T₀)
    (fixedLoading : (fun T => excessAdsorption (pressureAtFixedExcess T, T)) =ᶠ[𝓝 T₀]
      fun _ => fixedExcess)
    (pressurePartialNonzero : excessPressurePartial jacobian ≠ 0) :
    pressureSlope = -excessTemperaturePartial jacobian / excessPressurePartial jacobian := by
  have balance := fixedExcessLoading_derivative_balance excessAdsorption jacobian
    pressureAtFixedExcess T₀ fixedExcess pressureSlope excessDifferentiable
    pressureDerivative fixedLoading
  apply (eq_div_iff pressurePartialNonzero).2
  calc
    pressureSlope * excessPressurePartial jacobian =
        excessPressurePartial jacobian * pressureSlope := mul_comm _ _
    _ = -excessTemperaturePartial jacobian := by linarith

/-- At a local excess-adsorption maximum with nonzero temperature partial,
there is no differentiable pressure path satisfying the same fixed-loading
identity. This is nonexistence of a finite derivative, not an assertion that
Lean's total division produces an infinite value. -/
theorem no_differentiable_fixedExcessLoading_path_at_local_maximum
    (excessAdsorption : ℝ × ℝ → ℝ) (jacobian : (ℝ × ℝ) →L[ℝ] ℝ)
    (pressureAtFixedExcess : ℝ → ℝ) (T₀ fixedExcess : ℝ)
    (pressurePositive : 0 < pressureAtFixedExcess T₀) (temperaturePositive : 0 < T₀)
    (excessDifferentiable : HasFDerivAt excessAdsorption jacobian
      (pressureAtFixedExcess T₀, T₀))
    (localMaximum : IsLocalMax (fun P => excessAdsorption (P, T₀))
      (pressureAtFixedExcess T₀))
    (temperaturePartialNonzero : excessTemperaturePartial jacobian ≠ 0)
    (fixedLoading : (fun T => excessAdsorption (pressureAtFixedExcess T, T)) =ᶠ[𝓝 T₀]
      fun _ => fixedExcess) :
    ¬ ∃ pressureSlope, HasDerivAt pressureAtFixedExcess pressureSlope T₀ := by
  rintro ⟨pressureSlope, pressureDerivative⟩
  have balance := fixedExcessLoading_derivative_balance excessAdsorption jacobian
    pressureAtFixedExcess T₀ fixedExcess pressureSlope excessDifferentiable
    pressureDerivative fixedLoading
  have coordinatePath : HasDerivAt (fun P : ℝ => (P, T₀)) (1, 0)
      (pressureAtFixedExcess T₀) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have pressurePartialDerivative : HasDerivAt (fun P => excessAdsorption (P, T₀))
      (excessPressurePartial jacobian) (pressureAtFixedExcess T₀) := by
    simpa only [Function.comp_def, excessPressurePartial] using
      excessDifferentiable.comp_hasDerivAt (pressureAtFixedExcess T₀) coordinatePath
  have pressurePartialZero := localMaximum.hasDerivAt_eq_zero pressurePartialDerivative
  rw [pressurePartialZero, zero_mul, zero_add] at balance
  exact temperaturePartialNonzero balance

/-- The formal Eq. (25) quotient is totalized to zero at a zero denominator,
while the fixed-loading balance has no finite solution when `n_T ≠ 0`. Thus
the printed quotient has no derivative meaning at the maximum singularity. -/
theorem eq25_formal_quotient_limitation_at_zero_pressure_partial
    (pressurePartial temperaturePartial : ℝ)
    (pressurePartialZero : pressurePartial = 0)
    (temperaturePartialNonzero : temperaturePartial ≠ 0) :
    -temperaturePartial / pressurePartial = 0 ∧
      ¬ ∃ pressureSlope, pressurePartial * pressureSlope + temperaturePartial = 0 := by
  constructor
  · simp [pressurePartialZero]
  · rintro ⟨pressureSlope, balance⟩
    rw [pressurePartialZero, zero_mul, zero_add] at balance
    exact temperaturePartialNonzero balance

/-- Eq. (23) under the only convention admitted in this module: `deltaHS` is
the positive, constant `Q_st,IG` along the fixed-absolute-loading path on
`T > 0`. The pointwise ideal-gas heat equation is Eq. (15) rewritten using
`d(log P)/dT = P_T/P`. Equality of derivatives on the connected positive
interval supplies the integration constant. -/
theorem eq23_integrated_of_positive_constant_qst
    (R deltaHS : ℝ) (pressureAtFixedLoading : ℝ → ℝ) (dPdT : ℝ → ℝ)
    (gasConstantPositive : 0 < R) (deltaHSPositive : 0 < deltaHS)
    (pressurePositive : ∀ T ∈ Ioi (0 : ℝ), 0 < pressureAtFixedLoading T)
    (pressureDerivative : ∀ T ∈ Ioi (0 : ℝ),
      HasDerivAt pressureAtFixedLoading (dPdT T) T)
    (constantIdealGasHeat : ∀ T ∈ Ioi (0 : ℝ),
      deltaHS = T * dPdT T * (R * T / pressureAtFixedLoading T)) :
    ∃ C, ∀ T ∈ Ioi (0 : ℝ),
      Real.log (pressureAtFixedLoading T) = -deltaHS / (R * T) + C := by
  have gasConstantNonzero : R ≠ 0 := ne_of_gt gasConstantPositive
  have logDerivatives : ∀ T ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t => Real.log (pressureAtFixedLoading t))
        (deltaHS / (R * T ^ 2)) T := by
    intro T temperaturePositive
    have temperatureNonzero : T ≠ 0 := ne_of_gt temperaturePositive
    have pressureNonzero : pressureAtFixedLoading T ≠ 0 :=
      ne_of_gt (pressurePositive T temperaturePositive)
    have logarithmDerivative := (pressureDerivative T temperaturePositive).log pressureNonzero
    have derivativeIdentity : dPdT T / pressureAtFixedLoading T =
        deltaHS / (R * T ^ 2) := by
      rw [constantIdealGasHeat T temperaturePositive]
      field_simp [gasConstantNonzero, temperatureNonzero, pressureNonzero]
    simpa only [derivativeIdentity] using logarithmDerivative
  have primitiveDerivatives : ∀ T ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t => -deltaHS / (R * t)) (deltaHS / (R * T ^ 2)) T := by
    intro T temperaturePositive
    have temperatureNonzero : T ≠ 0 := ne_of_gt temperaturePositive
    have denominatorDerivative : HasDerivAt (fun t : ℝ => R * t) R T := by
      simpa using (hasDerivAt_id T).const_mul R
    have quotientDerivative := (hasDerivAt_const T (-deltaHS)).div denominatorDerivative
      (mul_ne_zero gasConstantNonzero temperatureNonzero)
    convert quotientDerivative using 1
    field_simp [gasConstantNonzero, temperatureNonzero]
    ring
  have logDifferentiable : DifferentiableOn ℝ
      (fun t => Real.log (pressureAtFixedLoading t)) (Ioi 0) := fun T hT =>
    (logDerivatives T hT).differentiableAt.differentiableWithinAt
  have primitiveDifferentiable : DifferentiableOn ℝ
      (fun t => -deltaHS / (R * t)) (Ioi 0) := fun T hT =>
    (primitiveDerivatives T hT).differentiableAt.differentiableWithinAt
  obtain ⟨C, integrationConstant⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq isPreconnected_Ioi
    logDifferentiable primitiveDifferentiable (fun T hT => by
      rw [(logDerivatives T hT).deriv, (primitiveDerivatives T hT).deriv])
  exact ⟨C, fun T hT => integrationConstant hT⟩

#print axioms eq11_fixedAbsoluteLoading_entropy_balance
#print axioms eq12_adsorption_entropy
#print axioms eq13_realGas_nonzeroAdsorbedMolarVolume
#print axioms eq14_realGas_zeroAdsorbedMolarVolume
#print axioms eq15_idealGas_zeroAdsorbedMolarVolume
#print axioms eq16_idealGas_nonzeroAdsorbedMolarVolume
#print axioms eq24_excessHeat_definition
#print axioms excess_jacobian_path
#print axioms fixedExcessLoading_derivative_balance
#print axioms eq25_fixedExcessLoading_implicit_derivative
#print axioms no_differentiable_fixedExcessLoading_path_at_local_maximum
#print axioms eq25_formal_quotient_limitation_at_zero_pressure_partial
#print axioms eq23_integrated_of_positive_constant_qst

end GeoLean.Dynamics.DualSiteThermodynamicReductions
