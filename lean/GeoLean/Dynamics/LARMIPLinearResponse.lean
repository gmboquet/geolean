import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# LARMIP-2 switch-on forcing and response-function recovery

Levermann et al., Earth System Dynamics 11 (2020), DOI
10.5194/esd-11-35-2020, physical PDF p. 8 (printed p. 42), Eqs. (3)–(4).

The paper assumes linear, time-translation-invariant response of ice-sheet
discharge to basal-melt anomalies. The first theorem shows that its Eq. (3)
convolution under a constant switch-on forcing is Eq. (4), using exact
interval-integral substitution. The second proves the stated derivative
recovery for nonzero forcing and continuous response.

Neither theorem derives linear ice-sheet response from mass/momentum/energy
conservation. The sector geometry, 16 ice-sheet simulators, ocean-temperature
scalings, melt sensitivity, numerical quadrature, and published projections
remain source-specific scientific obligations.
-/

namespace GeoLean.Dynamics.LARMIPLinearResponse

open intervalIntegral

noncomputable def convolution (forcing response : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, forcing τ * response (t - τ)

noncomputable def switchOnResponse (μ : ℝ) (response : ℝ → ℝ) (t : ℝ) : ℝ :=
  convolution (fun _ => μ) response t

/-- Eqs. (3)–(4): constant forcing turns convolution into the scaled
time integral of the response function. -/
theorem switch_on_equals_integrated_response
    (μ t : ℝ) (response : ℝ → ℝ) :
    switchOnResponse μ response t = μ * ∫ τ in (0 : ℝ)..t, response τ := by
  simp only [switchOnResponse, convolution, integral_const_mul,
    integral_comp_sub_left]
  simp

/-- Under continuity, differentiating the switch-on response and dividing
by the nonzero forcing recovers the response function exactly. -/
theorem recover_response_from_switch_on
    (μ t : ℝ) (response : ℝ → ℝ)
    (continuousResponse : Continuous response)
    (forcingNonzero : μ ≠ 0) :
    deriv (switchOnResponse μ response) t / μ = response t := by
  have integralDerivative :
      HasDerivAt (fun u : ℝ => ∫ τ in (0 : ℝ)..u, response τ)
        (response t) t :=
    (continuousResponse.integral_hasStrictDerivAt 0 t).hasDerivAt
  have switchOnDerivative :
      HasDerivAt (switchOnResponse μ response) (μ * response t) t := by
    convert integralDerivative.const_mul μ using 1
    funext u
    exact switch_on_equals_integrated_response μ u response
  rw [switchOnDerivative.deriv]
  field_simp [forcingNonzero]

#print axioms switch_on_equals_integrated_response
#print axioms recover_response_from_switch_on

end GeoLean.Dynamics.LARMIPLinearResponse
