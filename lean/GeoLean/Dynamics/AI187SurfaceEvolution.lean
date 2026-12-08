import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# AI187 surface-elevation equation from the paper's coupled balances

The published AI187 equations (1) and (2), on PDF physical page 5, state the
bedrock-interface and soil-thickness rates. Equation (7), on physical page 6,
is their sum because surface elevation is bedrock elevation plus soil thickness.
The exponential soil-production rate, density ratio, flux divergence, and
weathering sum are constitutive/model terms, not consequences of the Lean axiom
inventory or of a universal conservation law. The source model applies to a
soil-mantled landscape with fixed horizontal channels and the stated grid and
boundary conditions; this module proves the local equation identity only.
-/

namespace GeoLean.Dynamics.AI187SurfaceEvolution

noncomputable section

/-- The paper's exponential soil-production closure, `ε₀ exp(-H/H₀)`. -/
def productionRate (epsilon0 soilThickness scaleThickness : ℝ) : ℝ :=
  epsilon0 * Real.exp (-soilThickness / scaleThickness)

/-- Equation (1): bedrock-interface rate. -/
def bedrockRate (uplift production : ℝ) : ℝ := uplift - production

/-- Equation (2): soil-thickness rate, with `E = ∇ · qₛ`. -/
def soilRate (bedrockDensity soilDensity production erosion weathering : ℝ) : ℝ :=
  (bedrockDensity / soilDensity) * production - erosion - weathering

/-- `zₛ = zᵦ + H`: the surface rate is the sum of the two layer rates. -/
def surfaceRate (uplift bedrockDensity soilDensity production erosion weathering : ℝ) : ℝ :=
  bedrockRate uplift production +
    soilRate bedrockDensity soilDensity production erosion weathering

/-- AI187 Eq. (7) follows from Eqs. (1) and (2), `zₛ = zᵦ + H`, and Eq. (5)'s
    `W = H Σⱼ(...)`. The rates have units of length per time. -/
theorem surface_rate_from_layer_balances
    (uplift bedrockDensity soilDensity epsilon0 soilThickness scaleThickness
      erosion mineralWeatheringSum : ℝ)
    (_soilDensityPositive : 0 < soilDensity)
    (_scaleThicknessPositive : 0 < scaleThickness) :
    surfaceRate uplift bedrockDensity soilDensity
      (productionRate epsilon0 soilThickness scaleThickness)
      erosion (soilThickness * mineralWeatheringSum) =
    uplift - erosion +
      (bedrockDensity / soilDensity - 1) *
        productionRate epsilon0 soilThickness scaleThickness -
      soilThickness * mineralWeatheringSum := by
  unfold surfaceRate bedrockRate soilRate
  ring

#print axioms surface_rate_from_layer_balances

end

end GeoLean.Dynamics.AI187SurfaceEvolution
