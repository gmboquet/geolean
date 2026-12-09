import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import GeoLean.Dynamics.CausalDiscreteConvolution

/-!
# LARMIP-2 switch-on forcing and response-function recovery

Levermann et al., Earth System Dynamics 11 (2020), DOI
10.5194/esd-11-35-2020, physical PDF pp. 6 and 8 (printed pp. 40 and 42),
Eqs. (1)–(7).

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

/-- Source Eq. (1): region- and CMIP5-model-specific delayed linear scaling
from global surface-temperature anomaly to subsurface ocean anomaly. -/
def oceanAnomaly (alpha delay : ℝ) (globalAnomaly : ℝ → ℝ) (t : ℝ) : ℝ :=
  alpha * globalAnomaly (t - delay)

/-- Source Eq. (2): basal melt anomaly under the paper's linear sensitivity
closure. The coefficient `beta` is an empirical input. -/
def meltAnomaly (beta oceanTemperatureAnomaly : ℝ) : ℝ :=
  beta * oceanTemperatureAnomaly

/-- Eqs. (1) and (2) compose to the basal-melt forcing used by Eq. (3). -/
def meltFromGlobal (alpha beta delay : ℝ)
    (globalAnomaly : ℝ → ℝ) (t : ℝ) : ℝ :=
  meltAnomaly beta (oceanAnomaly alpha delay globalAnomaly t)

theorem melt_from_global_eq_product
    (alpha beta delay : ℝ) (globalAnomaly : ℝ → ℝ) (t : ℝ) :
    meltFromGlobal alpha beta delay globalAnomaly t =
      beta * alpha * globalAnomaly (t - delay) := by
  unfold meltFromGlobal meltAnomaly oceanAnomaly
  ring

/-- The source's two linear closures preserve superposition for a fixed
region, delay and coefficients. This does not assert that observed ocean or
ice-sheet dynamics are linear. -/
theorem melt_from_global_add
    (alpha beta delay : ℝ) (globalA globalB : ℝ → ℝ) (t : ℝ) :
    meltFromGlobal alpha beta delay (globalA + globalB) t =
      meltFromGlobal alpha beta delay globalA t +
        meltFromGlobal alpha beta delay globalB t := by
  simp [melt_from_global_eq_product, Pi.add_apply]
  ring

noncomputable def convolution (forcing response : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, forcing τ * response (t - τ)

/-- Eqs. (1)–(3) combined: with fixed ocean scaling, melt sensitivity and
delay, the global-temperature forcing factors out of the response integral.
This is an exact consequence of the source's linear closures. -/
theorem sea_level_from_global_factorization
    (alpha beta delay t : ℝ) (globalAnomaly response : ℝ → ℝ) :
    convolution (meltFromGlobal alpha beta delay globalAnomaly) response t =
      (beta * alpha) *
        convolution (fun τ => globalAnomaly (τ - delay)) response t := by
  unfold convolution
  simp_rw [melt_from_global_eq_product]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul]

/-- Printed Eq. (7) writes the same five-sector integrand with the regional
ocean coefficient before the melt sensitivity. -/
theorem paper_equation_seven
    (alpha beta delay t : ℝ) (globalAnomaly response : ℝ → ℝ) :
    convolution (meltFromGlobal alpha beta delay globalAnomaly) response t =
      (alpha * beta) *
        convolution (fun τ => globalAnomaly (τ - delay)) response t := by
  rw [sea_level_from_global_factorization]
  ring

/-- The paper's Eq. (5) power-law interpolation of its 4 and 8 m/year
switch-on simulations. The exponent is fitted to simulator output. -/
noncomputable def scaledResponseFour (alpha : ℝ) (responseEight : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((4 / 8 : ℝ) ^ (1 + alpha)) * responseEight t

/-- The paper's Eq. (6) power-law interpolation of its 16 and 8 m/year
switch-on simulations. -/
noncomputable def scaledResponseSixteen (alpha : ℝ) (responseEight : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((16 / 8 : ℝ) ^ (1 + alpha)) * responseEight t

theorem paper_equation_five (alpha t : ℝ) (responseEight : ℝ → ℝ) :
    scaledResponseFour alpha responseEight t =
      (2 : ℝ) ^ (-(1 + alpha)) * responseEight t := by
  unfold scaledResponseFour
  have hratio : (4 / 8 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [hratio, ← Real.rpow_neg_eq_inv_rpow]

theorem paper_equation_six (alpha t : ℝ) (responseEight : ℝ → ℝ) :
    scaledResponseSixteen alpha responseEight t =
      (2 : ℝ) ^ (1 + alpha) * responseEight t := by
  unfold scaledResponseSixteen
  norm_num

/-- The zero-exponent case is the paper's exact linear scaling check. -/
theorem linear_scaling_when_alpha_zero (t : ℝ) (responseEight : ℝ → ℝ) :
    scaledResponseFour 0 responseEight t = responseEight t / 2 ∧
      scaledResponseSixteen 0 responseEight t = 2 * responseEight t := by
  constructor
  · rw [paper_equation_five]
    norm_num
    ring
  · rw [paper_equation_six]
    norm_num

/-- The fitted exponent's sign has the paper-stated meaning for a positive
8 m/year response: positive is superlinear and negative is sublinear under
doubled forcing. -/
theorem exponent_classifies_sixteen_scaling
    (alpha t : ℝ) (responseEight : ℝ → ℝ)
    (positiveResponse : 0 < responseEight t) :
    (0 < alpha → 2 * responseEight t <
      scaledResponseSixteen alpha responseEight t) ∧
    (alpha < 0 → scaledResponseSixteen alpha responseEight t <
      2 * responseEight t) := by
  constructor
  · intro ha
    have hpow : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ (1 + alpha) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_one] at hpow
    rw [paper_equation_six]
    exact mul_lt_mul_of_pos_right hpow positiveResponse
  · intro ha
    have hpow : (2 : ℝ) ^ (1 + alpha) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_one] at hpow
    rw [paper_equation_six]
    exact mul_lt_mul_of_pos_right hpow positiveResponse

theorem exponent_classifies_four_scaling
    (alpha t : ℝ) (responseEight : ℝ → ℝ)
    (positiveResponse : 0 < responseEight t) :
    (0 < alpha → scaledResponseFour alpha responseEight t <
      responseEight t / 2) ∧
    (alpha < 0 → responseEight t / 2 <
      scaledResponseFour alpha responseEight t) := by
  have hhalf : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg_one]
    norm_num
  constructor
  · intro ha
    have hpow : (2 : ℝ) ^ (-(1 + alpha)) < (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [hhalf] at hpow
    rw [paper_equation_five]
    have h := mul_lt_mul_of_pos_right hpow positiveResponse
    nlinarith
  · intro ha
    have hpow : (2 : ℝ) ^ (-1 : ℝ) < (2 : ℝ) ^ (-(1 + alpha)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [hhalf] at hpow
    rw [paper_equation_five]
    have h := mul_lt_mul_of_pos_right hpow positiveResponse
    nlinarith

/-- Integrated basal-melt forcing in one sampled time interval. The time
step carries units of years when basal melt has units of metres per year. -/
def sampledIntegratedMelt {n : ℕ} (timeStep alpha beta delay : ℝ)
    (globalAnomaly : ℝ → ℝ) (k : Fin n) : ℝ :=
  timeStep * meltFromGlobal alpha beta delay globalAnomaly (k.val : ℝ)

/-- Finite-time analogue of Eqs. (1)–(3). A linear causal ice-response
operator whose response to each unit basal-melt pulse is the same shifted
kernel yields a convolution of the sampled, integrated melt forcing with
that kernel. This does not assert that any of the paper's 16 nonlinear
ice-sheet simulators satisfies the impulse-response premise, nor that the
discrete sum equals its continuous Eq. (3) without a quadrature bound. -/
theorem discrete_sea_level_from_linear_causal_ice_response {n : ℕ}
    (output : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (response : ℕ → ℝ)
    (impulseResponse : ∀ k t : Fin n,
      output (GeoLean.Dynamics.CausalDiscreteConvolution.impulse k) t =
        if k.val ≤ t.val then response (t.val - k.val) else 0)
    (timeStep alpha beta delay : ℝ)
    (globalAnomaly : ℝ → ℝ) (t : Fin n) :
    output (sampledIntegratedMelt timeStep alpha beta delay globalAnomaly) t =
      ∑ k : Fin n,
        if k.val ≤ t.val then
          (timeStep * beta * alpha *
            globalAnomaly ((k.val : ℝ) - delay)) *
            response (t.val - k.val)
        else 0 := by
  rw [GeoLean.Dynamics.CausalDiscreteConvolution.output_eq_causal_convolution
    output response impulseResponse]
  simp [GeoLean.Dynamics.CausalDiscreteConvolution.causalConvolution,
    sampledIntegratedMelt, melt_from_global_eq_product]
  congr 1
  funext k
  split_ifs <;> ring

/-- The archived projection notebooks use `for tp in range(0,t)`, so their
finite sum has a strict time inequality. This source-aligned theorem records
that exact indexing regime without silently adding a zero-lag term. -/
theorem notebook_sea_level_from_strict_causal_ice_response {n : ℕ}
    (output : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (response : ℕ → ℝ)
    (impulseResponse : ∀ k t : Fin n,
      output (GeoLean.Dynamics.CausalDiscreteConvolution.impulse k) t =
        if k.val < t.val then response (t.val - k.val) else 0)
    (timeStep alpha beta delay : ℝ)
    (globalAnomaly : ℝ → ℝ) (t : Fin n) :
    output (sampledIntegratedMelt timeStep alpha beta delay globalAnomaly) t =
      ∑ k : Fin n,
        if k.val < t.val then
          (timeStep * beta * alpha *
            globalAnomaly ((k.val : ℝ) - delay)) *
            response (t.val - k.val)
        else 0 := by
  rw [GeoLean.Dynamics.CausalDiscreteConvolution.output_eq_strict_causal_convolution
    output response impulseResponse]
  simp [GeoLean.Dynamics.CausalDiscreteConvolution.strictCausalConvolution,
    sampledIntegratedMelt, melt_from_global_eq_product]
  congr 1
  funext k
  split_ifs <;> ring

/-- The five-sector projection in the archived notebooks is the sum of five
strictly causal response calculations. Each sector may have its own ocean
scaling, delay, and ice response kernel; the shared melt sensitivity is an
explicit empirical input. This theorem derives the entire finite sector
aggregation from five linear shifted-impulse operators, without asserting
that the underlying ice-sheet simulators satisfy those premises. -/
theorem five_sector_notebook_projection {n : ℕ}
    (output : Fin 5 → (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (response : Fin 5 → ℕ → ℝ)
    (impulseResponse : ∀ r : Fin 5, ∀ k t : Fin n,
      output r (GeoLean.Dynamics.CausalDiscreteConvolution.impulse k) t =
        if k.val < t.val then response r (t.val - k.val) else 0)
    (timeStep beta : ℝ) (alpha delay : Fin 5 → ℝ)
    (globalAnomaly : ℝ → ℝ) (t : Fin n) :
    (∑ r : Fin 5,
      output r (sampledIntegratedMelt timeStep (alpha r) beta
        (delay r) globalAnomaly) t) =
      ∑ r : Fin 5, ∑ k : Fin n,
        if k.val < t.val then
          (timeStep * beta * alpha r *
            globalAnomaly ((k.val : ℝ) - delay r)) *
            response r (t.val - k.val)
        else 0 := by
  apply Finset.sum_congr rfl
  intro r _
  exact notebook_sea_level_from_strict_causal_ice_response
    (output r) (response r) (impulseResponse r)
    timeStep (alpha r) beta (delay r) globalAnomaly t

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

/-- Eqs. (1)–(4) do not determine a numerical response kernel from a
switch-on forcing alone: two continuous kernels yield different one-year
outputs under the same unit forcing. A simulator or observed response is a
separate scientific input. -/
theorem response_kernel_not_identified_by_forcing :
    switchOnResponse 1 (fun _ => 0) 1 ≠
      switchOnResponse 1 (fun _ => 1) 1 := by
  simp [switch_on_equals_integrated_response]

/-- A one-cell mass balance makes the closure gap explicit. Both systems
receive the same unit source and obey the same conservation equation, but
different discharge laws yield different stored mass. This is an
underdetermination example, not an ice-sheet simulator or a derivation of the
paper's empirical response functions. -/
def obeysMassBalance (source discharge storage : ℝ → ℝ) : Prop :=
  ∀ t, deriv storage t = source t - discharge t

theorem mass_conservation_alone_does_not_select_response :
    obeysMassBalance (fun _ => 1) (fun _ => 1) (fun _ => 0) ∧
      obeysMassBalance (fun _ => 1) (fun _ => 0) (fun t => t) ∧
      (fun _ : ℝ => 0) 1 ≠ (fun t : ℝ => t) 1 := by
  simp [obeysMassBalance]

#print axioms switch_on_equals_integrated_response
#print axioms recover_response_from_switch_on
#print axioms melt_from_global_eq_product
#print axioms melt_from_global_add
#print axioms sea_level_from_global_factorization
#print axioms paper_equation_seven
#print axioms paper_equation_five
#print axioms paper_equation_six
#print axioms linear_scaling_when_alpha_zero
#print axioms exponent_classifies_sixteen_scaling
#print axioms exponent_classifies_four_scaling
#print axioms discrete_sea_level_from_linear_causal_ice_response
#print axioms notebook_sea_level_from_strict_causal_ice_response
#print axioms five_sector_notebook_projection
#print axioms response_kernel_not_identified_by_forcing
#print axioms mass_conservation_alone_does_not_select_response

end GeoLean.Dynamics.LARMIPLinearResponse
