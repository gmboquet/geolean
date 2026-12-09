import GeoLean.Continuum.TimeDependentBoxBalance
import Mathlib.Tactic

/-!
# Mass continuity on a fixed finite-dimensional box

For density `ρ`, velocity `u`, and mass source `s`, the local field equation
`∂ₜρ + div(ρu) = s` implies a balance of total mass and outward mass flux.
The theorem works in any positive finite spatial dimension, including 3-D.
It assumes the local continuity equation, spatial flux regularity and
dominated time differentiation. A paper must still supply its domain,
composition, boundary conditions, material source and regime. A moving
domain requires Reynolds transport rather than this fixed-box theorem.

With coherent SI units: density kg/m³, velocity m/s, flux kg/(m² s), source
kg/(m³ s), and integrated inventory rate kg/s in the three-dimensional case.
-/

namespace GeoLean.Continuum.MassContinuityBox

open GeoLean.Continuum.LocalFieldToBoxBalance
open GeoLean.Continuum.TimeDependentBoxBalance
open MeasureTheory Set Finset Filter
open scoped Topology

/-- The local mass continuity field equation implies the exact fixed-volume
inventory balance. The supplied `massFluxJacobian` is the spatial derivative
of `ρu` on the box; it is not inferred from a material closure. -/
theorem mass_inventory_balance_of_local_continuity
    {n : ℕ} (lower upper : Fin (n + 1) → ℝ) (bounds : lower ≤ upper)
    (density densityRate : ℝ → ((Fin (n + 1) → ℝ) → ℝ))
    (velocity : ℝ → ((Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ))
    (source : (Fin (n + 1) → ℝ) → ℝ)
    (massFluxJacobian : (Fin (n + 1) → ℝ) →
      ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)))
    (exceptionSet : Set (Fin (n + 1) → ℝ))
    (t radius : ℝ) (bound : (Fin (n + 1) → ℝ) → ℝ)
    (radiusPositive : 0 < radius)
    (exceptionsCountable : exceptionSet.Countable)
    (massFluxContinuous : ContinuousOn
      (fun x j => density t x * velocity t x j) (Icc lower upper))
    (massFluxDerivative : ∀ x ∈
      (Set.pi univ fun j => Ioo (lower j) (upper j)) \ exceptionSet,
      HasFDerivAt (fun y j => density t y * velocity t y j)
        (massFluxJacobian x) x)
    (rateIntegrable : IntegrableOn (densityRate t) (Icc lower upper))
    (massFluxDivergenceIntegrable : IntegrableOn
      (fun x => ∑ j, massFluxJacobian x (Pi.single j 1) j)
      (Icc lower upper))
    (localContinuity : ∀ x ∈ Icc lower upper,
      densityRate t x +
        (∑ j, massFluxJacobian x (Pi.single j 1) j) = source x)
    (densityMeasurable : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (density s)
        (volume.restrict (Icc lower upper)))
    (densityIntegrable : Integrable (density t)
      (volume.restrict (Icc lower upper)))
    (rateMeasurable : AEStronglyMeasurable (densityRate t)
      (volume.restrict (Icc lower upper)))
    (rateBound : ∀ᵐ x ∂(volume.restrict (Icc lower upper)),
      ∀ s ∈ Metric.ball t radius, ‖densityRate s x‖ ≤ bound x)
    (boundIntegrable : Integrable bound
      (volume.restrict (Icc lower upper)))
    (pointwiseTimeDerivative : ∀ᵐ x ∂(volume.restrict (Icc lower upper)),
      ∀ s ∈ Metric.ball t radius,
        HasDerivAt (fun τ => density τ x) (densityRate s x) s) :
    deriv (fun τ => ∫ x in Icc lower upper, density τ x) t +
      ∑ j : Fin (n + 1),
        ((∫ x in Icc (lower ∘ j.succAbove) (upper ∘ j.succAbove),
            density t (j.insertNth (upper j) x) *
              velocity t (j.insertNth (upper j) x) j) -
          ∫ x in Icc (lower ∘ j.succAbove) (upper ∘ j.succAbove),
            density t (j.insertNth (lower j) x) *
              velocity t (j.insertNth (lower j) x) j) =
      ∫ x in Icc lower upper, source x := by
  let law : BoxLaw n := {
    lower := lower
    upper := upper
    storageRate := densityRate t
    source := source
    flux := fun x j => density t x * velocity t x j
    fluxJacobian := massFluxJacobian
    exceptionSet := exceptionSet
  }
  have lawValid : law.Valid := {
    bounds := bounds
    exceptionsCountable := exceptionsCountable
    fluxContinuous := massFluxContinuous
    fluxDerivative := massFluxDerivative
    storageIntegrable := rateIntegrable
    divergenceIntegrable := massFluxDivergenceIntegrable
    localLaw := localContinuity
  }
  exact inventory_balance_of_time_dependent_local_law law lawValid
    density densityRate t radius bound radiusPositive densityMeasurable
    densityIntegrable rateMeasurable rateBound boundIntegrable
    pointwiseTimeDerivative (by intro x hx; rfl)

#print axioms mass_inventory_balance_of_local_continuity

end GeoLean.Continuum.MassContinuityBox
