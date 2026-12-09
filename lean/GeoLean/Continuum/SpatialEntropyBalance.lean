import GeoLean.Continuum.LocalFieldToBoxBalance
import Mathlib.Tactic

/-!
# Spatial second-law control-volume balance

A local entropy ledger has storage rate plus outward entropy-flux divergence
equal to external entropy supply plus internal production. The mathematical
box theorem integrates that ledger. Nonnegative production then makes the
integrated storage-plus-flux at least the external supply. The result works
in any positive finite spatial dimension on a fixed rectangular box.

For an SI interpretation: entropy density is J/(K·m³), entropy flux is
J/(K·m²·s), and production and external supply are J/(K·m³·s).
Temperature, heat flux, chemical potentials, phase changes and material
closure are paper-specific premises; this module does not derive them.
-/

namespace GeoLean.Continuum.SpatialEntropyBalance

open GeoLean.Continuum.LocalFieldToBoxBalance
open MeasureTheory Set

variable {n : ℕ}

/-- An exact integrated entropy ledger with a separately exposed internal
production term. The local law and analytic regularity are contained in
`valid`; the source decomposition must be supplied by the application. -/
theorem entropy_ledger_with_production
    (law : BoxLaw n) (valid : law.Valid)
    (externalSupply production : (Fin (n + 1) → ℝ) → ℝ)
    (externalIntegrable : IntegrableOn externalSupply
      (Icc law.lower law.upper))
    (productionIntegrable : IntegrableOn production
      (Icc law.lower law.upper))
    (sourceDecomposition : ∀ x ∈ Icc law.lower law.upper,
      law.source x = externalSupply x + production x) :
    law.storageIntegral + law.boundaryFlux =
      (∫ x in Icc law.lower law.upper, externalSupply x) +
        ∫ x in Icc law.lower law.upper, production x := by
  calc
    law.storageIntegral + law.boundaryFlux = law.sourceIntegral :=
      law.exact_balance valid
    _ = ∫ x in Icc law.lower law.upper,
        externalSupply x + production x := by
      unfold BoxLaw.sourceIntegral
      exact setIntegral_congr_fun measurableSet_Icc sourceDecomposition
    _ = (∫ x in Icc law.lower law.upper, externalSupply x) +
        ∫ x in Icc law.lower law.upper, production x := by
      exact integral_add externalIntegrable productionIntegrable

/-- The integrated entropy inequality follows from pointwise nonnegative
production on the control volume. No sign restriction on external entropy
supply is required. -/
theorem entropy_inequality_of_nonnegative_production
    (law : BoxLaw n) (valid : law.Valid)
    (externalSupply production : (Fin (n + 1) → ℝ) → ℝ)
    (externalIntegrable : IntegrableOn externalSupply
      (Icc law.lower law.upper))
    (productionIntegrable : IntegrableOn production
      (Icc law.lower law.upper))
    (sourceDecomposition : ∀ x ∈ Icc law.lower law.upper,
      law.source x = externalSupply x + production x)
    (productionNonnegative : ∀ x ∈ Icc law.lower law.upper,
      0 ≤ production x) :
    (∫ x in Icc law.lower law.upper, externalSupply x) ≤
      law.storageIntegral + law.boundaryFlux := by
  have ledger := entropy_ledger_with_production law valid externalSupply
    production externalIntegrable productionIntegrable sourceDecomposition
  have productionIntegralNonnegative :
      0 ≤ ∫ x in Icc law.lower law.upper, production x :=
    setIntegral_nonneg measurableSet_Icc productionNonnegative
  linarith

#print axioms entropy_ledger_with_production
#print axioms entropy_inequality_of_nonnegative_production

end GeoLean.Continuum.SpatialEntropyBalance
