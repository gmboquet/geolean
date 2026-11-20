import GeoLean.EventBounds

open MeasureTheory

-- A larger success event inherits the smaller event's failure upper bound;
-- the reverse direction needs a new premise.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (source destination : Set Ω) (δ : ℝ)
    (inclusion : source ⊆ destination) (bound : μ.real destinationᶜ ≤ δ) :
    μ.real sourceᶜ ≤ δ := by
  exact GeoLean.EventBounds.success_inclusion μ source destination δ inclusion bound
