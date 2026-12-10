import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# High-curvature river-meandering kinematics

Sylvester, Durkin, and Covault, *High curvatures drive river meandering*,
Geology 47 (2019), DOI `10.1130/G45608.1`; reviewed publisher PDF SHA-256
`f55b303594fa96d2194eff489ffbb6ba6a2084b76293545c9037501d717df87b`.
All four source equations are on physical page 2 of the preserved
ahead-of-issue layout.

This module proves the bounded routes HCM-PD1 through HCM-PD3. Equation (1)
is the prescribed nominal migration law `R0 = k_l W/R`, with nonzero radius
and signed real curvature and migration. Equations (3) and (4) prescribe the
exponential weight and its decay rate; positive depth and friction factor
select the decaying branch when `k = 1`. Equation (2) is a normalized
semi-infinite upstream convolution. Its general reduction theorems explicitly
assume Bochner integrability (hence finiteness) of the kernel and weighted
input, together with a nonzero denominator.

Source units are documentation, not Lean dimensional inference: `W`, `R`,
`D`, `s`, and `xi` use coherent length units; `k_l`, `R0`, and `R1` use
migration-rate units; `alpha` is inverse length; and `G`, `k`, `C_f`, `Omega`,
and `Gamma` are dimensionless. The source values `Omega = -1` and
`Gamma = 2.5` are preserved exactly. No positivity of migration is inferred.

Finite-centerline truncation, endpoint conventions, quadrature, parameter
calibration, observations, and statistical replay are outside this module.
The equations are empirical/kinematic closures and are not derived here from
fluid, sediment, or bank conservation laws.
-/

namespace GeoLean.Dynamics.HighCurvatureMeandering

open MeasureTheory Set

noncomputable section

/- Integrability premises are intentional mathematical domain declarations,
even where totalized Lean integration makes an algebraic proof not consume them. -/
set_option linter.unusedVariables false

/-- Equation (1): nominal migration from local dimensionless curvature.
Physical use requires `R ≠ 0`; the sign of `R` is retained. -/
def nominalMigration (kl W R : ℝ) : ℝ := kl * W / R

/-- Clearing the nonzero radius in Eq. (1) recovers `R0 * R = k_l * W`. -/
theorem nominalMigration_mul_radius (kl W R : ℝ) (radiusNonzero : R ≠ 0) :
    nominalMigration kl W R * R = kl * W := by
  exact div_mul_cancel₀ _ radiusNonzero

/-- Zero channel width, hence zero local dimensionless curvature on a
nonsingular branch, gives zero nominal migration. -/
theorem nominalMigration_zero_width (kl R : ℝ) :
    nominalMigration kl 0 R = 0 := by
  simp [nominalMigration]

/-- Reversing signed curvature reverses nominal migration without changing
its magnitude. -/
theorem nominalMigration_neg_radius (kl W R : ℝ) :
    nominalMigration kl W (-R) = -nominalMigration kl W R := by
  unfold nominalMigration
  ring

/-- A positive `k_l * W` numerator and negative signed radius give negative
nominal migration. No blanket positivity convention is imposed. -/
theorem nominalMigration_neg_of_negative_radius (kl W R : ℝ)
    (numeratorPositive : 0 < kl * W) (radiusNegative : R < 0) :
    nominalMigration kl W R < 0 := by
  exact div_neg_of_pos_of_neg numeratorPositive radiusNegative

/-- Equation (4): decay rate `alpha = 2 * k * C_f / D`. -/
def decayRate (k Cf D : ℝ) : ℝ := 2 * k * Cf / D

/-- With the source substitution `k = 1`, Eq. (4) is `alpha = 2 * C_f / D`. -/
theorem decayRate_k_one (Cf D : ℝ) : decayRate 1 Cf D = 2 * Cf / D := by
  norm_num [decayRate]

/-- Positive friction factor and water depth put the `k = 1` physical branch
in the positive, decaying regime. -/
theorem decayRate_pos (Cf D : ℝ) (CfPositive : 0 < Cf) (DPositive : 0 < D) :
    0 < decayRate 1 Cf D := by
  simpa [decayRate] using
    (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) CfPositive) DPositive)

/-- Equation (3): exponential upstream weight `G(xi) = exp(-alpha * xi)`. -/
noncomputable def upstreamWeight (alpha xi : ℝ) : ℝ := Real.exp (-alpha * xi)

/-- The exponential weight is strictly positive for every real decay rate and
upstream distance. Decay and normalizability additionally require `alpha > 0`. -/
theorem upstreamWeight_pos (alpha xi : ℝ) : 0 < upstreamWeight alpha xi := by
  exact Real.exp_pos _

/-- On the decaying branch, the upstream weight lies in `(0, 1]` for every
nonnegative upstream distance. -/
theorem upstreamWeight_mem_Ioc (alpha xi : ℝ)
    (alphaPositive : 0 < alpha) (xiNonnegative : 0 ≤ xi) :
    upstreamWeight alpha xi ∈ Ioc 0 1 := by
  refine ⟨upstreamWeight_pos alpha xi, ?_⟩
  unfold upstreamWeight
  rw [Real.exp_le_one_iff]
  have productNonnegative : 0 ≤ alpha * xi :=
    mul_nonneg alphaPositive.le xiNonnegative
  nlinarith

/-- The decaying exponential is Bochner-integrable on the source's
semi-infinite upstream domain `(0, ∞)`. -/
theorem upstreamWeight_integrableOn (alpha : ℝ) (alphaPositive : 0 < alpha) :
    IntegrableOn (upstreamWeight alpha) (Ioi 0) := by
  have exponentNegative : -alpha < 0 := neg_neg_iff_pos.mpr alphaPositive
  unfold upstreamWeight
  simpa only [neg_mul] using
    (integrableOn_exp_mul_Ioi exponentNegative (0 : ℝ))

/-- Equation (3) has the exact improper area `1 / alpha` when `alpha > 0`. -/
theorem integral_upstreamWeight (alpha : ℝ) (alphaPositive : 0 < alpha) :
    (∫ xi in Ioi (0 : ℝ), upstreamWeight alpha xi) = 1 / alpha := by
  have exponentNegative : -alpha < 0 := neg_neg_iff_pos.mpr alphaPositive
  simpa [upstreamWeight, one_div] using
    (integral_exp_mul_Ioi exponentNegative (0 : ℝ))

/-- Equation (2): predicted migration from a local term and a normalized
upstream convolution. Integrability and a finite nonzero denominator are
premises of the reduction theorems below, not hidden in this real-valued
formula. -/
noncomputable def normalizedUpstreamMigration
    (Omega Gamma : ℝ) (R0 G : ℝ → ℝ) (s : ℝ) : ℝ :=
  Omega * R0 s +
    (Gamma * ∫ xi in Ioi (0 : ℝ), R0 (s - xi) * G xi) /
      (∫ xi in Ioi (0 : ℝ), G xi)

/-- The source's Eq. (2) parameter branch, with `Omega = -1` and
`Gamma = 2.5` preserved. -/
noncomputable def sourcePredictedMigration (R0 G : ℝ → ℝ) (s : ℝ) : ℝ :=
  normalizedUpstreamMigration (-1) 2.5 R0 G s

/-- On the positive exponential-kernel branch, the normalized Eq. (2)
denominator is `1 / alpha`, so division by it introduces a factor `alpha`.
The weighted-input integrability premise explicitly excludes a non-finite
numerator from the intended mathematical interpretation. -/
theorem normalizedUpstreamMigration_exponential
    (Omega Gamma alpha s : ℝ) (R0 : ℝ → ℝ)
    (alphaPositive : 0 < alpha)
    (weightedIntegrableFinite : IntegrableOn
      (fun xi => R0 (s - xi) * upstreamWeight alpha xi) (Ioi 0)) :
    normalizedUpstreamMigration Omega Gamma R0 (upstreamWeight alpha) s =
      Omega * R0 s + Gamma * alpha *
        (∫ xi in Ioi (0 : ℝ), R0 (s - xi) * upstreamWeight alpha xi) := by
  have denominatorValue := integral_upstreamWeight alpha alphaPositive
  have denominatorNonzero :
      (∫ xi in Ioi (0 : ℝ), upstreamWeight alpha xi) ≠ 0 := by
    rw [denominatorValue]
    exact one_div_ne_zero alphaPositive.ne'
  unfold normalizedUpstreamMigration
  rw [denominatorValue]
  field_simp [denominatorNonzero, alphaPositive.ne']

/-- For constant input, normalized Eq. (2) preserves the upstream constant
before adding the local `Omega` term. Bochner integrability supplies explicit
finite-integral hypotheses; the denominator is separately required nonzero. -/
theorem normalizedUpstreamMigration_constant
    (Omega Gamma : ℝ) (G : ℝ → ℝ) (s c : ℝ)
    (kernelIntegrableFinite : IntegrableOn G (Ioi 0))
    (weightedIntegrableFinite : IntegrableOn (fun xi => c * G xi) (Ioi 0))
    (denominatorNonzero : (∫ xi in Ioi (0 : ℝ), G xi) ≠ 0) :
    normalizedUpstreamMigration Omega Gamma (fun _ => c) G s =
      (Omega + Gamma) * c := by
  unfold normalizedUpstreamMigration
  simp only
  rw [integral_const_mul]
  field_simp [denominatorNonzero]

/-- Zero input gives zero predicted migration under the same explicit
well-posedness premises. -/
theorem normalizedUpstreamMigration_zero
    (Omega Gamma : ℝ) (G : ℝ → ℝ) (s : ℝ)
    (kernelIntegrableFinite : IntegrableOn G (Ioi 0))
    (weightedIntegrableFinite : IntegrableOn (fun xi => (0 : ℝ) * G xi) (Ioi 0))
    (denominatorNonzero : (∫ xi in Ioi (0 : ℝ), G xi) ≠ 0) :
    normalizedUpstreamMigration Omega Gamma (fun _ => (0 : ℝ)) G s = 0 := by
  have reduction := normalizedUpstreamMigration_constant Omega Gamma G s 0
    kernelIntegrableFinite weightedIntegrableFinite denominatorNonzero
  simpa using reduction

/-- HCM-PD3 constant-input result on the source parameter branch:
`R1 = (Omega + Gamma) * c = 1.5 * c`. -/
theorem sourcePredictedMigration_constant
    (G : ℝ → ℝ) (s c : ℝ)
    (kernelIntegrableFinite : IntegrableOn G (Ioi 0))
    (weightedIntegrableFinite : IntegrableOn (fun xi => c * G xi) (Ioi 0))
    (denominatorNonzero : (∫ xi in Ioi (0 : ℝ), G xi) ≠ 0) :
    sourcePredictedMigration (fun _ => c) G s = (1.5 : ℝ) * c := by
  unfold sourcePredictedMigration
  rw [normalizedUpstreamMigration_constant (-1) 2.5 G s c
    kernelIntegrableFinite weightedIntegrableFinite denominatorNonzero]
  norm_num

/-- On the source parameter branch, zero input reduces exactly to zero. -/
theorem sourcePredictedMigration_zero
    (G : ℝ → ℝ) (s : ℝ)
    (kernelIntegrableFinite : IntegrableOn G (Ioi 0))
    (weightedIntegrableFinite : IntegrableOn (fun xi => (0 : ℝ) * G xi) (Ioi 0))
    (denominatorNonzero : (∫ xi in Ioi (0 : ℝ), G xi) ≠ 0) :
    sourcePredictedMigration (fun _ => (0 : ℝ)) G s = 0 := by
  have reduction := sourcePredictedMigration_constant G s 0
    kernelIntegrableFinite weightedIntegrableFinite denominatorNonzero
  simpa using reduction

#print axioms nominalMigration
#print axioms decayRate
#print axioms upstreamWeight
#print axioms normalizedUpstreamMigration
#print axioms sourcePredictedMigration
#print axioms nominalMigration_mul_radius
#print axioms nominalMigration_zero_width
#print axioms nominalMigration_neg_radius
#print axioms nominalMigration_neg_of_negative_radius
#print axioms decayRate_k_one
#print axioms decayRate_pos
#print axioms upstreamWeight_pos
#print axioms upstreamWeight_mem_Ioc
#print axioms upstreamWeight_integrableOn
#print axioms integral_upstreamWeight
#print axioms normalizedUpstreamMigration_exponential
#print axioms normalizedUpstreamMigration_constant
#print axioms normalizedUpstreamMigration_zero
#print axioms sourcePredictedMigration_constant
#print axioms sourcePredictedMigration_zero

end

end GeoLean.Dynamics.HighCurvatureMeandering
