import GeoLean.Numerics.PointCellMean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Signed defects for an oriented resistive interface

The point flux times the integrated resistance is the closing head drop
minus a spatial remainder. Signed slope bounds on the two portions of the
path give a quadratic-distance integral bound. The same argument in time
bounds the difference between a time integral and its closing rectangle.
-/

namespace GeoLean.Numerics.ResistiveInterfaceDefect

open MeasureTheory Set intervalIntegral
open scoped Interval

/-- An oriented linearly growing pointwise bound integrates with the
signed quadratic-distance weight. This also applies to the time distance
measured backward from the closing instant. -/
theorem linear_distance_integral_band
    (f : ℝ → ℝ) {length lower upper : ℝ} (order : 0 ≤ length)
    (integrable : IntervalIntegrable f volume 0 length)
    (bound : ∀ x ∈ Icc 0 length, lower * x ≤ f x ∧ f x ≤ upper * x) :
    lower * (length ^ 2 / 2) ≤ (∫ x in (0 : ℝ)..length, f x) ∧
      (∫ x in (0 : ℝ)..length, f x) ≤ upper * (length ^ 2 / 2) := by
  have idIntegrable : IntervalIntegrable (fun x : ℝ => x) volume 0 length :=
    continuous_id.intervalIntegrable 0 length
  have low := integral_mono_on order (idIntegrable.const_mul lower) integrable
    (fun x hx => (bound x hx).1)
  have high := integral_mono_on order integrable (idIntegrable.const_mul upper)
    (fun x hx => (bound x hx).2)
  rw [integral_const_mul, integral_id] at low high
  constructor
  · nlinarith only [low]
  · nlinarith only [high]

/-- For an arbitrary positive resistance field it suffices to bound the
weighted slope-departure integrals. Discontinuous resistivity is allowed. -/
theorem resistance_split (resistivity flux : ℝ → ℝ) (left right faceFlux : ℝ)
    (rIntegrable : IntervalIntegrable resistivity volume left right)
    (productIntegrable : IntervalIntegrable (fun x => flux x * resistivity x) volume left right) :
    (∫ x in left..right, (flux x - faceFlux) * resistivity x) =
      (∫ x in left..right, flux x * resistivity x) -
        faceFlux * (∫ x in left..right, resistivity x) := by
  have integrand : (fun x => (flux x - faceFlux) * resistivity x) =
      fun x => flux x * resistivity x - faceFlux * resistivity x := by
    funext x
    ring
  rw [integrand, integral_sub productIntegrable (rIntegrable.const_mul faceFlux), integral_const_mul]

/-- Separate the conductance discrepancy from the signed discrepancy in
projected head drop and the integrated spatial remainder. Native drop and
conductance are those at the same projected closing state. -/
theorem closing_flux_defect
    (resistance nativeConductance modelDrop projectionError remainder faceFlux : ℝ)
    (positive : 0 < resistance)
    (balance : resistance * faceFlux + remainder = modelDrop + projectionError) :
    faceFlux - nativeConductance * modelDrop =
      (resistance⁻¹ - nativeConductance) * modelDrop +
        resistance⁻¹ * (projectionError - remainder) := by
  field_simp [positive.ne'] <;> nlinarith only [balance]

/-- Combine the two positive spatial moments with the closing rate and the
signed time moment, preserving the orientation of the upper and lower paths. -/
theorem integrated_transfer_defect (integrated nativeFlux faceFlux duration timeRemainder : ℝ)
    (support : integrated - duration * faceFlux = timeRemainder) :
    integrated - duration * nativeFlux = duration * (faceFlux - nativeFlux) + timeRemainder := by
  rw [← support]
  ring

end GeoLean.Numerics.ResistiveInterfaceDefect
