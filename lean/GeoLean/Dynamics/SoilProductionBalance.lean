import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Algebraic conservation laws for a soil-production split step.

The released CosmoTadpole `SoilProd.m` step updates bedrock elevation by
`B' = B + (ρₛ/ρᵣ)(H - H')` and mineral fractions by mixing newly produced
soil with parent rock. These theorems apply to a cell for which the ordinary
production rule is active. They do not establish that a numerical output
follows the rule, that the exponential soil update is accurate, or that a
coupled landscape simulation is scientifically validated. -/

namespace GeoLean.Dynamics.SoilProductionBalance

/-- Bedrock elevation after a soil-production thickness update. -/
def bedrockAfter (soilDensity bedrockDensity initialBedrock initialSoil finalSoil : ℚ) : ℚ :=
  initialBedrock + (soilDensity / bedrockDensity) * (initialSoil - finalSoil)

/-- The soil and bedrock mass change is exactly zero for the split step. -/
theorem soil_bedrock_mass_balance
    (soilDensity bedrockDensity initialBedrock initialSoil finalSoil : ℚ)
    (bedrockDensityNonzero : bedrockDensity ≠ 0) :
    soilDensity * finalSoil +
      bedrockDensity * bedrockAfter soilDensity bedrockDensity initialBedrock initialSoil finalSoil =
    soilDensity * initialSoil + bedrockDensity * initialBedrock := by
  unfold bedrockAfter
  field_simp
  ring

/-- Mineral fraction after the new soil has mixed with parent-rock mineral. -/
def mineralAfter (initialFraction parentFraction initialSoil finalSoil : ℚ) : ℚ :=
  (initialFraction * initialSoil + parentFraction * (finalSoil - initialSoil)) / finalSoil

/-- Mineral inventory equals preexisting inventory plus parent-rock supply. -/
theorem mineral_inventory_balance
    (initialFraction parentFraction initialSoil finalSoil : ℚ)
    (finalSoilNonzero : finalSoil ≠ 0) :
    mineralAfter initialFraction parentFraction initialSoil finalSoil * finalSoil =
    initialFraction * initialSoil + parentFraction * (finalSoil - initialSoil) := by
  unfold mineralAfter
  field_simp

end GeoLean.Dynamics.SoilProductionBalance
