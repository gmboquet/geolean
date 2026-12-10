import GeoLean.Continuum.LocalFieldToCellBalance
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Entropy production in a stationary conducting medium

All rates are per unit volume at a fixed instant. The local-equilibrium
storage relation is for a rigid medium of fixed composition carrying heat
along one Cartesian coordinate. Temperature is absolute, the heat source
is thermalized locally, and positive flux points toward increasing x.
-/

namespace GeoLean.Physics.FourierEntropy

open MeasureTheory Set

/-- The independent physical and differentiability assumptions at a point.
Conductivity can vary in space and may vanish. -/
structure ConductionAt (temperature heatFlux : ℝ → ℝ)
    (x gradient fluxSlope conductivity energyRate entropyRate heatSource : ℝ) : Prop where
  positiveTemperature : 0 < temperature x
  nonnegativeConductivity : 0 ≤ conductivity
  temperatureDerivative : HasDerivAt temperature gradient x
  fluxDerivative : HasDerivAt heatFlux fluxSlope x
  energyBalance : energyRate + fluxSlope = heatSource
  localEquilibrium : temperature x * entropyRate = energyRate
  fourier : heatFlux x = -conductivity * gradient

variable {temperature heatFlux : ℝ → ℝ}
variable {x gradient fluxSlope conductivity energyRate entropyRate heatSource : ℝ}

/-- Differentiate the entropy flux and use the first law and Fourier closure.
The rightmost term is the internal entropy production density. -/
theorem local_entropy_balance
    (law : ConductionAt temperature heatFlux x gradient fluxSlope conductivity
      energyRate entropyRate heatSource) :
    entropyRate + deriv (fun y => heatFlux y / temperature y) x =
      heatSource / temperature x + conductivity * gradient ^ 2 / temperature x ^ 2 := by
  have hT := law.positiveTemperature.ne'
  rw [(law.fluxDerivative.fun_div law.temperatureDerivative hT).deriv, law.fourier,
    ← law.energyBalance, ← law.localEquilibrium]
  field_simp [hT]
  ring

/-- The second-law inequality follows with the same external heat source,
including a heat sink. -/
theorem local_entropy_inequality
    (law : ConductionAt temperature heatFlux x gradient fluxSlope conductivity
      energyRate entropyRate heatSource) :
    heatSource / temperature x ≤
      entropyRate + deriv (fun y => heatFlux y / temperature y) x := by
  rw [local_entropy_balance law]
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg law.nonnegativeConductivity (sq_nonneg _)) (sq_nonneg _))

/-- Integrate the local inequality on an ordered interval of unit cross
section. The two boundary terms retain the temperatures of their own faces. -/
theorem cell_entropy_inequality
    (a b : ℝ) (ordered : a ≤ b)
    (temperature heatFlux gradient fluxSlope conductivity energyRate entropyRate heatSource : ℝ → ℝ)
    (laws : ∀ x ∈ Icc a b, ConductionAt temperature heatFlux x (gradient x)
      (fluxSlope x) (conductivity x) (energyRate x) (entropyRate x) (heatSource x))
    (storageIntegrable : IntervalIntegrable entropyRate volume a b)
    (fluxDerivativeIntegrable :
      IntervalIntegrable (deriv (fun y => heatFlux y / temperature y)) volume a b)
    (supplyIntegrable : IntervalIntegrable (fun y => heatSource y / temperature y) volume a b) :
    (∫ x in a..b, heatSource x / temperature x) ≤
      (∫ x in a..b, entropyRate x) + heatFlux b / temperature b - heatFlux a / temperature a := by
  let flux := fun y => heatFlux y / temperature y
  have derivative : ∀ x ∈ uIcc a b, HasDerivAt flux (deriv flux x) x := by
    intro x hx
    have law := laws x (by simpa [uIcc_of_le ordered] using hx)
    exact (law.fluxDerivative.fun_div law.temperatureDerivative law.positiveTemperature.ne').differentiableAt.hasDerivAt
  have balance := GeoLean.Continuum.LocalFieldToCellBalance.interval_balance_of_local_conservation
    a b entropyRate flux (deriv flux) (fun x => entropyRate x + deriv flux x)
    storageIntegrable fluxDerivativeIntegrable derivative (fun _ _ => rfl)
  change _ ≤ (∫ x in a..b, entropyRate x) + flux b - flux a
  rw [balance]
  exact intervalIntegral.integral_mono_on ordered supplyIntegrable
    (storageIntegrable.add fluxDerivativeIntegrable) (fun x hx => local_entropy_inequality (laws x hx))

#print axioms local_entropy_balance
#print axioms local_entropy_inequality
#print axioms cell_entropy_inequality

end GeoLean.Physics.FourierEntropy
