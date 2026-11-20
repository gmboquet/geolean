import GeoLean.EventBounds

open scoped BigOperators
open MeasureTheory

-- Shared-law membership and marginal bounds alone do not justify an independent
-- product formula. The only admitted result gives min(1,sum delta_i).
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (bad : Fin 2 → Set Ω)
    (bound : ∀ i, μ.real (bad i) ≤ (1/100:ℝ)) :
    μ.real (⋃ i, bad i) ≤ (199/10000:ℝ) := by
  exact GeoLean.EventBounds.finite_union μ bad (fun _ ↦ (1/100:ℝ)) bound
