import GeoLean.Hydrology.Air2StreamBalances
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Guarded constitutive and discharge algebra for air2stream

The affine heat flux, sinusoidal inflow closure and discharge--volume power law
are modeling premises, not consequences of conservation.  This module proves
only their exact algebraic mapping to main Eq. (7), positive-domain facts for
real powers, and stationary/equilibrium rearrangements for main Eq. (11) and
supplement Eq. (34).  Taylor truncation and empirical closure errors remain
outside the proved scope.
-/

namespace GeoLean.Hydrology.Air2StreamConstitutive

noncomputable section

/-- Eight calibrated parameters in the order printed in main Eq. (7). -/
structure Parameters where
  a₁ : ℝ
  a₂ : ℝ
  a₃ : ℝ
  a₄ : ℝ
  a₅ : ℝ
  a₆ : ℝ
  a₇ : ℝ
  a₈ : ℝ

/-- Main Eq. (5), after the affine surface-flux and mean-inflow closures. -/
def physicalTendency (A V h₀ hₐ h_w Ta Q That Tw : ℝ) : ℝ :=
  (A / V) * (h₀ + hₐ * Ta - h_w * Tw) + (Q / V) * (That - Tw)

/-- Main Eq. (7).  The cosine is supplied as an argument so that this algebraic
module does not silently choose time interpolation or a stage-time rule. -/
def air2streamTendency (p : Parameters) (δ θ Ta phaseCos Tw : ℝ) : ℝ :=
  δ⁻¹ * (p.a₁ + p.a₂ * Ta - p.a₃ * Tw +
    θ * (p.a₅ + p.a₆ * phaseCos - p.a₈ * Tw))

/-- Reference-normalized discharge. -/
def normalizedDischarge (Q Qbar : ℝ) : ℝ := Q / Qbar

/-- Main Eq. (6) and its calibrated exponent generalization use a real power. -/
def normalizedVolume (θ exponent : ℝ) : ℝ := Real.rpow θ exponent

/-- Physical-to-calibrated mapping obtained by inserting `V=δ*Vbar`,
`Q=θ*Qbar`, and `That=T0+T1*cos` into main Eq. (5). -/
def physicalParameters (A Vbar Qbar h₀ hₐ h_w T0 T1 exponent phase : ℝ) : Parameters where
  a₁ := A * h₀ / Vbar
  a₂ := A * hₐ / Vbar
  a₃ := A * h_w / Vbar
  a₄ := exponent
  a₅ := Qbar * T0 / Vbar
  a₆ := Qbar * T1 / Vbar
  a₇ := phase
  a₈ := Qbar / Vbar

theorem normalizedDischarge_pos {Q Qbar : ℝ} (hQ : 0 < Q) (hQbar : 0 < Qbar) :
    0 < normalizedDischarge Q Qbar := div_pos hQ hQbar

theorem normalizedVolume_pos {θ exponent : ℝ} (hθ : 0 < θ) :
    0 < normalizedVolume θ exponent := Real.rpow_pos_of_pos hθ _

/-- Exact physical-to-calibrated reduction under the declared closures. -/
theorem physicalTendency_eq_air2stream
    (A V Vbar Qbar h₀ hₐ h_w Ta Q T0 T1 phaseCos Tw θ exponent phase : ℝ)
    (hδ : normalizedVolume θ exponent ≠ 0) (hVbar : Vbar ≠ 0)
    (hV : V = normalizedVolume θ exponent * Vbar)
    (hQ : Q = θ * Qbar) :
    physicalTendency A V h₀ hₐ h_w Ta Q (T0 + T1 * phaseCos) Tw =
      air2streamTendency (physicalParameters A Vbar Qbar h₀ hₐ h_w T0 T1 exponent phase)
        (normalizedVolume θ exponent) θ Ta phaseCos Tw := by
  subst V
  subst Q
  unfold physicalTendency air2streamTendency physicalParameters
  dsimp
  field_simp [hδ, hVbar]

/-- Unrescaled stationary temperature, supplement Eq. (34). -/
def unscaledEquilibrium (p : Parameters) (θ Ta phaseCos : ℝ) : ℝ :=
  (p.a₁ + p.a₂ * Ta + θ * (p.a₅ + p.a₆ * phaseCos)) / (p.a₃ + θ * p.a₈)

/-- Main Eq. (11), retaining the printed `e_i=a_i/a₃` ratios directly. -/
def scaledEquilibrium (p : Parameters) (θ Ta phaseCos : ℝ) : ℝ :=
  (1 + θ * (p.a₈ / p.a₃))⁻¹ *
    (p.a₁ / p.a₃ + (p.a₂ / p.a₃) * Ta +
      θ * (p.a₅ / p.a₃ + (p.a₆ / p.a₃) * phaseCos))

theorem scaledEquilibrium_eq_unscaled
    (p : Parameters) (θ Ta phaseCos : ℝ)
    (ha₃ : p.a₃ ≠ 0) (hA₃ : p.a₃ + θ * p.a₈ ≠ 0) :
    scaledEquilibrium p θ Ta phaseCos = unscaledEquilibrium p θ Ta phaseCos := by
  unfold scaledEquilibrium unscaledEquilibrium
  field_simp [ha₃, hA₃]

/-- Zero tendency gives exactly the guarded stationary expression.  A general
nonzero derivative is not neglected by this theorem. -/
theorem unscaledEquilibrium_of_zero_tendency
    (p : Parameters) (δ θ Ta phaseCos Tw : ℝ)
    (hδ : δ ≠ 0) (hA₃ : p.a₃ + θ * p.a₈ ≠ 0)
    (hstationary : air2streamTendency p δ θ Ta phaseCos Tw = 0) :
    Tw = unscaledEquilibrium p θ Ta phaseCos := by
  have hδinv : δ⁻¹ ≠ 0 := inv_ne_zero hδ
  have hnumerator : p.a₁ + p.a₂ * Ta - p.a₃ * Tw +
      θ * (p.a₅ + p.a₆ * phaseCos - p.a₈ * Tw) = 0 := by
    exact (mul_eq_zero.mp hstationary).resolve_left hδinv
  unfold unscaledEquilibrium
  field_simp [hA₃]
  nlinarith [hnumerator]

#print axioms Parameters
#print axioms physicalTendency
#print axioms air2streamTendency
#print axioms normalizedDischarge
#print axioms normalizedVolume
#print axioms physicalParameters
#print axioms normalizedDischarge_pos
#print axioms normalizedVolume_pos
#print axioms physicalTendency_eq_air2stream
#print axioms unscaledEquilibrium
#print axioms scaledEquilibrium
#print axioms scaledEquilibrium_eq_unscaled
#print axioms unscaledEquilibrium_of_zero_tendency

end

end GeoLean.Hydrology.Air2StreamConstitutive
