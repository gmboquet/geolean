import GeoLean.Composition

open GeoLean.MatrixBounds

-- An actual residual inequality does not supply inverse stability.
example (A : Fin 2 → Fin 2 → ℝ) (s r : ℝ) (hr : 0 ≤ r)
    (u v b : Fin 2 → ℝ) (solution : applyMatrix A u=b)
    (residual : squareNorm (fun i ↦ b i-applyMatrix A v i) ≤ r^2) :
    Real.sqrt (squareNorm (fun i ↦ u i-v i)) ≤ r/s := by
  exact GeoLean.Composition.residual_error A s r hr u v b solution residual
