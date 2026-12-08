import Mathlib.Tactic

/-!
# Slab break-off thermal density closure

Piccolo et al., JGR Solid Earth (2026), DOI 10.1029/2025JB032004,
original physical PDF page 3, equation (3). The paper's LaMEM model uses
`ρ(T) = ρᵣ (1 - α (T - Tᵣ))` for each rock phase. Here `ρᵣ` is reference
density, `α` thermal expansivity, and `Tᵣ` reference temperature. These
theorems establish consequences of that declared material closure, with
all sign and temperature-range premises stated explicitly.

The material law itself, its calibration by rock phase, its coupling to
mass/momentum/energy conservation, and the simulator remain separate
scientific obligations. No claim about observed slab break-off follows.
-/

namespace GeoLean.Dynamics.SlabBreakoffThermalDensity

def thermalDensity (referenceDensity expansivity referenceTemperature
    temperature : ℝ) : ℝ :=
  referenceDensity * (1 - expansivity * (temperature - referenceTemperature))

/-- Algebraic model of the simple density assignment in the cited LaMEM
`src/constEq.cpp` branch. The branch conditions and variable bindings are
separate premises, not claims that any particular paper run used that branch. -/
def lamemSimpleDensityBranch (referenceDensity compressibilityFactor
    thermalFactor : ℝ) : ℝ :=
  referenceDensity * compressibilityFactor * thermalFactor

theorem lamem_simple_branch_reduces_to_equation3
    (referenceDensity expansivity referenceTemperature temperature
      compressibilityFactor thermalFactor : ℝ)
    (noPressureCorrection : compressibilityFactor = 1)
    (thermalFactorBinding :
      thermalFactor = 1 - expansivity * (temperature - referenceTemperature)) :
    lamemSimpleDensityBranch referenceDensity compressibilityFactor thermalFactor =
      thermalDensity referenceDensity expansivity referenceTemperature
        temperature := by
  simp [lamemSimpleDensityBranch, thermalDensity, noPressureCorrection,
    thermalFactorBinding]

theorem density_at_reference_temperature
    (referenceDensity expansivity referenceTemperature : ℝ) :
    thermalDensity referenceDensity expansivity referenceTemperature
      referenceTemperature = referenceDensity := by
  simp [thermalDensity]

theorem density_temperature_difference
    (referenceDensity expansivity referenceTemperature first second : ℝ) :
    thermalDensity referenceDensity expansivity referenceTemperature second -
      thermalDensity referenceDensity expansivity referenceTemperature first =
        -(referenceDensity * expansivity) * (second - first) := by
  unfold thermalDensity
  ring

theorem density_nonincreasing_in_temperature
    (referenceDensity expansivity referenceTemperature first second : ℝ)
    (referenceDensityNonnegative : 0 ≤ referenceDensity)
    (expansivityNonnegative : 0 ≤ expansivity)
    (temperatureOrder : first ≤ second) :
    thermalDensity referenceDensity expansivity referenceTemperature second ≤
      thermalDensity referenceDensity expansivity referenceTemperature first := by
  rw [← sub_nonpos]
  rw [density_temperature_difference]
  have h : 0 ≤ referenceDensity * expansivity * (second - first) :=
    mul_nonneg (mul_nonneg referenceDensityNonnegative expansivityNonnegative)
      (sub_nonneg.mpr temperatureOrder)
  linarith

theorem density_positive_in_model_range
    (referenceDensity expansivity referenceTemperature temperature : ℝ)
    (referenceDensityPositive : 0 < referenceDensity)
    (temperatureRange :
      expansivity * (temperature - referenceTemperature) < 1) :
    0 < thermalDensity referenceDensity expansivity referenceTemperature
      temperature := by
  unfold thermalDensity
  exact mul_pos referenceDensityPositive (sub_pos.mpr temperatureRange)

#print axioms density_at_reference_temperature
#print axioms lamem_simple_branch_reduces_to_equation3
#print axioms density_temperature_difference
#print axioms density_nonincreasing_in_temperature
#print axioms density_positive_in_model_range

end GeoLean.Dynamics.SlabBreakoffThermalDensity
