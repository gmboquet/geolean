import GeoLean.Dynamics.DualSiteIsostericDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Fixed-pressure temperature direction of dual-site Langmuir coverage

Hu, Zhang, Liu, and Thaika, *A developed dual-site Langmuir model to represent
the high-pressure methane adsorption and thermodynamic parameters in shale*,
International Journal of Coal Science & Technology 10, article 59 (2023), DOI
`10.1007/s40789-023-00629-x`; original PDF SHA-256
`8b491d150a85fad7a27436ea46b6e5c91eecde82e3426f131bca9256ba5d058a`.
The source anchors are physical page 5, Eqs. (5)--(7), and physical page 7,
Eq. (20).

This module reuses the coverage, Arrhenius closure, and derivative definitions
from `DualSiteIsostericDerivative`. For fixed positive `A_i`, `E_i`, `R`, and
`P`, with `0 ≤ alpha ≤ 1`, it proves that each
`K_i(T) = A_i * exp (-E_i / (R*T))` is positive and strictly increasing on
positive temperatures, and that dual-site coverage has a strictly positive
fixed-pressure temperature partial. Consequently coverage is strictly
increasing on `T > 0`.

This is a consequence of the mathematical source model under the stated
positive-energy convention. It conflicts with the paper's narrative that
adsorption decreases as temperature increases; this module does not resolve
that conflict or certify the physical narrative. The empirical source regime
is 40--100 °C and pressures up to 30 MPa, while the theorem is a mathematical
statement on all positive temperatures and at any fixed positive pressure,
not an experimental extrapolation claim. No fitted values are replayed.

The result concerns normalized absolute-loading coverage only. For positive
`n_max`, multiplying by that constant preserves the direction, but this module
does not formalize excess adsorption. In particular, no excess-adsorption
monotonicity follows because the Gibbs factor also depends on temperature and
pressure.
-/

namespace GeoLean.Dynamics.DualSiteTemperatureDirection

open Set
open GeoLean.Dynamics.DualSiteIsostericDerivative

/-- The fixed-pressure temperature partial obtained by summing the two
site-wise products `theta_Ki * K_i,T`. -/
noncomputable def coverageTemperaturePartial
    (alpha K1 K2 E1 E2 R T P : ℝ) : ℝ :=
  coverageK1Partial alpha K1 P * arrheniusTemperaturePartial K1 E1 R T +
    coverageK2Partial alpha K2 P * arrheniusTemperaturePartial K2 E2 R T

/-- Dual-site coverage as a function of temperature at fixed pressure and fixed
Arrhenius parameters. -/
noncomputable def temperatureCoverage
    (alpha A1 A2 E1 E2 R P T : ℝ) : ℝ :=
  coverage alpha (arrhenius A1 E1 R T) (arrhenius A2 E2 R T) P

/-- Every Arrhenius affinity with positive prefactor is strictly positive. -/
theorem arrhenius_pos {A E R T : ℝ} (prefactorPositive : 0 < A) :
    0 < arrhenius A E R T := by
  exact mul_pos prefactorPositive (Real.exp_pos _)

/-- The explicit Arrhenius temperature derivative is positive for positive
affinity, energy, gas constant, and temperature. -/
theorem arrheniusTemperaturePartial_pos {K E R T : ℝ}
    (affinityPositive : 0 < K) (energyPositive : 0 < E)
    (gasConstantPositive : 0 < R) (temperaturePositive : 0 < T) :
    0 < arrheniusTemperaturePartial K E R T := by
  exact div_pos (mul_pos affinityPositive energyPositive)
    (mul_pos gasConstantPositive (sq_pos_of_pos temperaturePositive))

/-- The temperature derivative of the source Arrhenius closure is strictly
positive under its positive-parameter domain. -/
theorem arrhenius_temperaturePartial_pos {A E R T : ℝ}
    (prefactorPositive : 0 < A) (energyPositive : 0 < E)
    (gasConstantPositive : 0 < R) (temperaturePositive : 0 < T) :
    0 < arrheniusTemperaturePartial (arrhenius A E R T) E R T :=
  arrheniusTemperaturePartial_pos (arrhenius_pos prefactorPositive)
    energyPositive gasConstantPositive temperaturePositive

/-- The actual `deriv` of the source Arrhenius closure is strictly positive on
the positive-parameter domain. -/
theorem arrhenius_deriv_pos {A E R T : ℝ}
    (prefactorPositive : 0 < A) (energyPositive : 0 < E)
    (gasConstantPositive : 0 < R) (temperaturePositive : 0 < T) :
    0 < deriv (fun t : ℝ => arrhenius A E R t) T := by
  rw [(hasDerivAt_arrhenius A E R T gasConstantPositive.ne'
    temperaturePositive.ne').deriv]
  exact arrhenius_temperaturePartial_pos prefactorPositive energyPositive
    gasConstantPositive temperaturePositive

/-- Each source Arrhenius affinity is strictly increasing on positive
 temperatures for fixed positive prefactor, energy, and gas constant. -/
theorem arrhenius_strictMonoOn_positive {A E R : ℝ}
    (prefactorPositive : 0 < A) (energyPositive : 0 < E)
    (gasConstantPositive : 0 < R) :
    StrictMonoOn (fun T : ℝ => arrhenius A E R T) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro T temperaturePositive
    exact (hasDerivAt_arrhenius A E R T gasConstantPositive.ne'
      temperaturePositive.ne').continuousAt.continuousWithinAt
  · intro T temperaturePositive
    rw [interior_Ioi] at temperaturePositive
    rw [(hasDerivAt_arrhenius A E R T gasConstantPositive.ne'
      temperaturePositive.ne').deriv]
    exact arrhenius_temperaturePartial_pos prefactorPositive energyPositive
      gasConstantPositive temperaturePositive

/-- The derivative of dual-site coverage along temperature at fixed pressure is
exactly the sum of the two site-wise products. -/
theorem hasDerivAt_temperatureCoverage
    (alpha A1 A2 E1 E2 R P T : ℝ)
    (firstPrefactorPositive : 0 < A1) (secondPrefactorPositive : 0 < A2)
    (pressurePositive : 0 < P)
    (gasConstantNonzero : R ≠ 0) (temperatureNonzero : T ≠ 0) :
    HasDerivAt (fun t : ℝ => temperatureCoverage alpha A1 A2 E1 E2 R P t)
      (coverageTemperaturePartial alpha (arrhenius A1 E1 R T)
        (arrhenius A2 E2 R T) E1 E2 R T P) T := by
  have firstDenominatorPositive :
      0 < 1 + arrhenius A1 E1 R T * P := by
    have productPositive : 0 < arrhenius A1 E1 R T * P :=
      mul_pos (arrhenius_pos firstPrefactorPositive) pressurePositive
    linarith
  have secondDenominatorPositive :
      0 < 1 + arrhenius A2 E2 R T * P := by
    have productPositive : 0 < arrhenius A2 E2 R T * P :=
      mul_pos (arrhenius_pos secondPrefactorPositive) pressurePositive
    linarith
  have derivative := hasDerivAt_coverage_along alpha T
    (arrheniusTemperaturePartial (arrhenius A1 E1 R T) E1 R T)
    (arrheniusTemperaturePartial (arrhenius A2 E2 R T) E2 R T) 0
    (fun t => arrhenius A1 E1 R t) (fun t => arrhenius A2 E2 R t)
    (fun _ => P)
    (hasDerivAt_arrhenius A1 E1 R T gasConstantNonzero temperatureNonzero)
    (hasDerivAt_arrhenius A2 E2 R T gasConstantNonzero temperatureNonzero)
    (hasDerivAt_const T P) firstDenominatorPositive.ne'
    secondDenominatorPositive.ne'
  simpa [temperatureCoverage, coverageTemperaturePartial] using derivative

/-- The actual `deriv` of fixed-pressure temperature coverage equals the
site-wise temperature-partial expression. -/
theorem deriv_temperatureCoverage
    (alpha A1 A2 E1 E2 R P T : ℝ)
    (firstPrefactorPositive : 0 < A1) (secondPrefactorPositive : 0 < A2)
    (pressurePositive : 0 < P)
    (gasConstantNonzero : R ≠ 0) (temperatureNonzero : T ≠ 0) :
    deriv (fun t : ℝ => temperatureCoverage alpha A1 A2 E1 E2 R P t) T =
      coverageTemperaturePartial alpha (arrhenius A1 E1 R T)
        (arrhenius A2 E2 R T) E1 E2 R T P :=
  (hasDerivAt_temperatureCoverage alpha A1 A2 E1 E2 R P T
    firstPrefactorPositive secondPrefactorPositive pressurePositive
    gasConstantNonzero temperatureNonzero).deriv

/-- The fixed-pressure temperature partial is strictly positive, including the
endpoint cases `alpha = 0` and `alpha = 1`. -/
theorem coverageTemperaturePartial_pos
    {alpha K1 K2 E1 E2 R T P : ℝ}
    (firstAffinityPositive : 0 < K1) (secondAffinityPositive : 0 < K2)
    (firstEnergyPositive : 0 < E1) (secondEnergyPositive : 0 < E2)
    (gasConstantPositive : 0 < R) (temperaturePositive : 0 < T)
    (pressurePositive : 0 < P)
    (alphaNonnegative : 0 ≤ alpha) (alphaLeOne : alpha ≤ 1) :
    0 < coverageTemperaturePartial alpha K1 K2 E1 E2 R T P := by
  have firstDenominatorPositive : 0 < 1 + K1 * P := by
    have productPositive : 0 < K1 * P := mul_pos firstAffinityPositive pressurePositive
    linarith
  have secondDenominatorPositive : 0 < 1 + K2 * P := by
    have productPositive : 0 < K2 * P := mul_pos secondAffinityPositive pressurePositive
    linarith
  have firstPartialNonnegative : 0 ≤ coverageK1Partial alpha K1 P := by
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr alphaLeOne) pressurePositive.le)
      (sq_nonneg _)
  have firstArrheniusDerivativePositive :
      0 < arrheniusTemperaturePartial K1 E1 R T :=
    arrheniusTemperaturePartial_pos firstAffinityPositive firstEnergyPositive
      gasConstantPositive temperaturePositive
  have secondArrheniusDerivativePositive :
      0 < arrheniusTemperaturePartial K2 E2 R T :=
    arrheniusTemperaturePartial_pos secondAffinityPositive secondEnergyPositive
      gasConstantPositive temperaturePositive
  rcases eq_or_lt_of_le alphaNonnegative with alphaZero | alphaPositive
  · subst alpha
    have firstPartialPositive : 0 < coverageK1Partial 0 K1 P := by
      exact div_pos (mul_pos (by norm_num : (0 : ℝ) < 1 - 0) pressurePositive)
        (sq_pos_of_pos firstDenominatorPositive)
    unfold coverageTemperaturePartial
    have firstProductPositive :
        0 < coverageK1Partial 0 K1 P * arrheniusTemperaturePartial K1 E1 R T :=
      mul_pos firstPartialPositive firstArrheniusDerivativePositive
    have secondProductNonnegative :
        0 ≤ coverageK2Partial 0 K2 P * arrheniusTemperaturePartial K2 E2 R T := by
      simp [coverageK2Partial]
    linarith
  · have secondPartialPositive : 0 < coverageK2Partial alpha K2 P :=
      div_pos (mul_pos alphaPositive pressurePositive)
        (sq_pos_of_pos secondDenominatorPositive)
    unfold coverageTemperaturePartial
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg firstPartialNonnegative firstArrheniusDerivativePositive.le)
      (mul_pos secondPartialPositive secondArrheniusDerivativePositive)

/-- The actual fixed-pressure temperature derivative of dual-site coverage is
strictly positive on the source model's positive-parameter domain. -/
theorem temperatureCoverage_deriv_pos
    (alpha A1 A2 E1 E2 R P T : ℝ)
    (firstPrefactorPositive : 0 < A1) (secondPrefactorPositive : 0 < A2)
    (firstEnergyPositive : 0 < E1) (secondEnergyPositive : 0 < E2)
    (gasConstantPositive : 0 < R) (temperaturePositive : 0 < T)
    (pressurePositive : 0 < P)
    (alphaNonnegative : 0 ≤ alpha) (alphaLeOne : alpha ≤ 1) :
    0 < deriv (fun t : ℝ => temperatureCoverage alpha A1 A2 E1 E2 R P t) T := by
  rw [deriv_temperatureCoverage alpha A1 A2 E1 E2 R P T
    firstPrefactorPositive secondPrefactorPositive pressurePositive
    gasConstantPositive.ne' temperaturePositive.ne']
  exact coverageTemperaturePartial_pos (arrhenius_pos firstPrefactorPositive)
    (arrhenius_pos secondPrefactorPositive) firstEnergyPositive secondEnergyPositive
    gasConstantPositive temperaturePositive pressurePositive alphaNonnegative alphaLeOne

/-- For fixed positive Arrhenius parameters and fixed positive pressure,
dual-site coverage is strictly increasing on positive temperatures. This is a
model-coverage theorem, not a physical decreasing-adsorption or an
excess-adsorption theorem. -/
theorem temperatureCoverage_strictMonoOn_positive
    {alpha A1 A2 E1 E2 R P : ℝ}
    (firstPrefactorPositive : 0 < A1) (secondPrefactorPositive : 0 < A2)
    (firstEnergyPositive : 0 < E1) (secondEnergyPositive : 0 < E2)
    (gasConstantPositive : 0 < R) (pressurePositive : 0 < P)
    (alphaNonnegative : 0 ≤ alpha) (alphaLeOne : alpha ≤ 1) :
    StrictMonoOn (fun T : ℝ => temperatureCoverage alpha A1 A2 E1 E2 R P T) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro T temperaturePositive
    exact (hasDerivAt_temperatureCoverage alpha A1 A2 E1 E2 R P T
      firstPrefactorPositive secondPrefactorPositive pressurePositive
      gasConstantPositive.ne' temperaturePositive.ne').continuousAt.continuousWithinAt
  · intro T temperaturePositive
    rw [interior_Ioi] at temperaturePositive
    exact temperatureCoverage_deriv_pos alpha A1 A2 E1 E2 R P T
      firstPrefactorPositive secondPrefactorPositive firstEnergyPositive
      secondEnergyPositive gasConstantPositive temperaturePositive pressurePositive
      alphaNonnegative alphaLeOne

#print axioms coverageTemperaturePartial
#print axioms temperatureCoverage
#print axioms arrhenius_pos
#print axioms arrheniusTemperaturePartial_pos
#print axioms arrhenius_temperaturePartial_pos
#print axioms arrhenius_deriv_pos
#print axioms arrhenius_strictMonoOn_positive
#print axioms hasDerivAt_temperatureCoverage
#print axioms deriv_temperatureCoverage
#print axioms coverageTemperaturePartial_pos
#print axioms temperatureCoverage_deriv_pos
#print axioms temperatureCoverage_strictMonoOn_positive

end GeoLean.Dynamics.DualSiteTemperatureDirection
