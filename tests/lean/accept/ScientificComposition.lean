import GeoLean.Composition

open GeoLean.MatrixBounds

-- A numerical theorem depends on the stable-operator proposition, not on a
-- Gershgorin certificate or a particular solver's implementation.
example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℝ) (s : ℝ) (stable : GeoLean.Composition.Stable A s)
    (b : ι → ℝ) : ∃! u, applyMatrix A u=b :=
  GeoLean.Composition.unique_solution A s stable b

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (e : ℝ)
    (bound : Real.sqrt (squareNorm (fun i ↦ u i-v i)) ≤ e) (j : ι) :
    |u j-v j| ≤ e := GeoLean.Composition.coordinate_of_norm u v e bound j
