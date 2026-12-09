import GeoLean.Continuum.LocalFieldToBoxBalance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# From a time-dependent local field law to control-volume inventory

The derivative of an integral of a time-dependent density is not automatic.
This module exposes the measurability, integrability and domination conditions
under which the derivative enters a fixed rectangular control volume, then
composes that result with the local-divergence-to-face-flux theorem. A moving
domain requires an additional Reynolds transport theorem.
-/

namespace GeoLean.Continuum.TimeDependentBoxBalance

open MeasureTheory Set Filter
open scoped Topology

variable {n : ℕ}

/-- Differentiate the inventory of a field on a fixed rectangular box when
the time derivative has an integrable local bound. The result also proves
integrability of the rate at the selected time. -/
theorem inventory_derivative_of_dominated_field
    (lower upper : Fin (n + 1) → ℝ)
    (density densityRate : ℝ → ((Fin (n + 1) → ℝ) → ℝ))
    (t radius : ℝ) (bound : (Fin (n + 1) → ℝ) → ℝ)
    (radiusPositive : 0 < radius)
    (densityMeasurable : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (density s) (volume.restrict (Icc lower upper)))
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
    Integrable (densityRate t) (volume.restrict (Icc lower upper)) ∧
      HasDerivAt
        (fun τ => ∫ x in Icc lower upper, density τ x)
        (∫ x in Icc lower upper, densityRate t x) t := by
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    radiusPositive densityMeasurable densityIntegrable rateMeasurable
    rateBound boundIntegrable pointwiseTimeDerivative

/-- A time-dependent density whose local rate agrees with a valid box law
obeys an inventory ODE: `dM/dt + outward flux = integrated source`.
All temporal regularity and the physical local law are explicit premises. -/
theorem inventory_balance_of_time_dependent_local_law
    (law : LocalFieldToBoxBalance.BoxLaw n) (valid : law.Valid)
    (density densityRate : ℝ → ((Fin (n + 1) → ℝ) → ℝ))
    (t radius : ℝ) (bound : (Fin (n + 1) → ℝ) → ℝ)
    (radiusPositive : 0 < radius)
    (densityMeasurable : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (density s)
        (volume.restrict (Icc law.lower law.upper)))
    (densityIntegrable : Integrable (density t)
      (volume.restrict (Icc law.lower law.upper)))
    (rateMeasurable : AEStronglyMeasurable (densityRate t)
      (volume.restrict (Icc law.lower law.upper)))
    (rateBound : ∀ᵐ x ∂(volume.restrict (Icc law.lower law.upper)),
      ∀ s ∈ Metric.ball t radius, ‖densityRate s x‖ ≤ bound x)
    (boundIntegrable : Integrable bound
      (volume.restrict (Icc law.lower law.upper)))
    (pointwiseTimeDerivative :
      ∀ᵐ x ∂(volume.restrict (Icc law.lower law.upper)),
        ∀ s ∈ Metric.ball t radius,
          HasDerivAt (fun τ => density τ x) (densityRate s x) s)
    (rateMatchesLocalLaw : ∀ x ∈ Icc law.lower law.upper,
      law.storageRate x = densityRate t x) :
    deriv (fun τ => ∫ x in Icc law.lower law.upper, density τ x) t +
      law.boundaryFlux = law.sourceIntegral := by
  have hDerivative :=
    (inventory_derivative_of_dominated_field law.lower law.upper density
      densityRate t radius bound radiusPositive densityMeasurable
      densityIntegrable rateMeasurable rateBound boundIntegrable
      pointwiseTimeDerivative).2
  have hRateIntegral : law.storageIntegral =
      ∫ x in Icc law.lower law.upper, densityRate t x := by
    exact setIntegral_congr_fun measurableSet_Icc rateMatchesLocalLaw
  have hInventoryRate := hDerivative.deriv
  rw [← hRateIntegral] at hInventoryRate
  rw [hInventoryRate]
  exact law.exact_balance valid

/-- A source-specific time-dependent density and its fixed control volume.
`densityRate` is a field supplied independently of the spatial flux; its
agreement with the box law is a separate validity condition. -/
structure TimeBoxLaw (n : ℕ) where
  law : LocalFieldToBoxBalance.BoxLaw n
  density : ℝ → ((Fin (n + 1) → ℝ) → ℝ)
  densityRate : ℝ → ((Fin (n + 1) → ℝ) → ℝ)
  time : ℝ
  radius : ℝ
  bound : (Fin (n + 1) → ℝ) → ℝ

/-- Exact analytic and physical premises required for a time-dependent box
model. They can be checked independently against a source paper. -/
structure TimeBoxLaw.Valid (model : TimeBoxLaw n) : Prop where
  localBoxValid : model.law.Valid
  radiusPositive : 0 < model.radius
  densityMeasurable : ∀ᶠ s in 𝓝 model.time,
    AEStronglyMeasurable (model.density s)
      (volume.restrict (Icc model.law.lower model.law.upper))
  densityIntegrable : Integrable (model.density model.time)
    (volume.restrict (Icc model.law.lower model.law.upper))
  rateMeasurable : AEStronglyMeasurable (model.densityRate model.time)
    (volume.restrict (Icc model.law.lower model.law.upper))
  rateBound : ∀ᵐ x ∂(volume.restrict (Icc model.law.lower model.law.upper)),
    ∀ s ∈ Metric.ball model.time model.radius,
      ‖model.densityRate s x‖ ≤ model.bound x
  boundIntegrable : Integrable model.bound
    (volume.restrict (Icc model.law.lower model.law.upper))
  pointwiseTimeDerivative :
    ∀ᵐ x ∂(volume.restrict (Icc model.law.lower model.law.upper)),
      ∀ s ∈ Metric.ball model.time model.radius,
        HasDerivAt (fun τ => model.density τ x) (model.densityRate s x) s
  rateMatchesLocalLaw : ∀ x ∈ Icc model.law.lower model.law.upper,
    model.law.storageRate x = model.densityRate model.time x

/-- The exact control-volume inventory balance of a valid time-dependent
box model. -/
theorem TimeBoxLaw.inventory_balance (model : TimeBoxLaw n)
    (valid : model.Valid) :
    deriv (fun τ => ∫ x in Icc model.law.lower model.law.upper,
      model.density τ x) model.time +
      model.law.boundaryFlux = model.law.sourceIntegral := by
  exact inventory_balance_of_time_dependent_local_law model.law
    valid.localBoxValid model.density model.densityRate model.time
    model.radius model.bound valid.radiusPositive valid.densityMeasurable
    valid.densityIntegrable valid.rateMeasurable valid.rateBound
    valid.boundIntegrable valid.pointwiseTimeDerivative
    valid.rateMatchesLocalLaw

#print axioms inventory_derivative_of_dominated_field
#print axioms inventory_balance_of_time_dependent_local_law
#print axioms TimeBoxLaw.inventory_balance

end GeoLean.Continuum.TimeDependentBoxBalance
