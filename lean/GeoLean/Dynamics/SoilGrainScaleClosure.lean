import Mathlib.Tactic

/-!
# Soil grain-scale porosity closure, bounded to Eqs. (4)–(7)

Ruehlmann and Körschens, *Analytical modelling of soil porosity and bulk
density across the soil organic matter and land-use continuum*, Scientific
Reports 12, 7085 (2022), DOI `10.1038/s41598-022-11099-7`; original PDF
SHA-256 `19daf389f0a704fc514880cae86eac9d2b02aabb41760fa19ae5e2a97d1ffefb`.
The source anchors are physical page 4, Eq. (2), and physical page 5,
Eqs. (4)–(7).

Equation (4) is prior-work input and remains an explicit premise. Equation
(5) follows from `η = 1 - φ`; Eq. (6) follows from `ρ_b = ρ_s η`. For Eq. (7),
the two explicitly GF-modified constituent bulk densities are substituted
into conservative Eq. (2). Positive densities and coordination numbers,
`GF > 1`, composition bounds, and all relevant nonzero denominators are
stated as source-domain hypotheses even where Lean's total division makes
the final substitution valid more generally.

Printed Eq. (8) is deliberately not formalized here. Its final mineral
packing bracket prints a product where direct substitution requires a sum.
That unresolved source discrepancy also blocks the page-9 coordination-
number inversion; no correction is silently assumed.
-/

namespace GeoLean.Dynamics.SoilGrainScaleClosure

/-- Printed Eq. (5), conditional on imported Eq. (4) and the packing-density
complement `η = 1 - φ`. -/
theorem paper_eq5_porosity_of_imported_eq4
    (coordination porosity packingDensity : ℝ)
    (_coordinationPositive : 0 < coordination)
    (packingDenominatorNonzero : coordination + 2 * Real.sqrt 3 ≠ 0)
    (importedEq4 :
      packingDensity = coordination / (coordination + 2 * Real.sqrt 3))
    (packingComplement : packingDensity = 1 - porosity) :
    porosity = 2 * Real.sqrt 3 / (coordination + 2 * Real.sqrt 3) := by
  calc
    porosity = 1 - packingDensity := by linarith
    _ = 1 - coordination / (coordination + 2 * Real.sqrt 3) := by
      rw [importedEq4]
    _ = 2 * Real.sqrt 3 / (coordination + 2 * Real.sqrt 3) := by
      field_simp [packingDenominatorNonzero]
      ring

/-- Printed Eq. (6), conditional on imported Eq. (4) and the bulk-density
relation `ρ_b = ρ_s η`. -/
theorem paper_eq6_bulk_density_of_imported_eq4
    (particleDensity coordination packingDensity bulkDensity : ℝ)
    (particleDensityPositive : 0 < particleDensity)
    (_coordinationPositive : 0 < coordination)
    (packingDenominatorNonzero : coordination + 2 * Real.sqrt 3 ≠ 0)
    (importedEq4 :
      packingDensity = coordination / (coordination + 2 * Real.sqrt 3))
    (bulkDensityFromPacking : bulkDensity = particleDensity * packingDensity) :
    bulkDensity =
      particleDensity * coordination / (coordination + 2 * Real.sqrt 3) := by
  rw [bulkDensityFromPacking, importedEq4]
  field_simp [packingDenominatorNonzero]

/-- Printed Eq. (7) from conservative Eq. (2) and the source's explicitly
GF-modified Eq. (6) for each constituent. `SOM` is the organic mass fraction;
`OM` and `M` subscripts are encoded by the corresponding variable names. -/
theorem paper_eq7_porosity_of_gf_modified_conservative_eq2
    (som particleDensityOM particleDensityM bulkDensityOM bulkDensityM
      coordinationOM coordinationM geometricFactorOM geometricFactorM
      porosity : ℝ)
    (_somNonnegative : 0 ≤ som)
    (_somLeOne : som ≤ 1)
    (_particleDensityOMPositive : 0 < particleDensityOM)
    (_particleDensityMPositive : 0 < particleDensityM)
    (_bulkDensityOMPositive : 0 < bulkDensityOM)
    (_bulkDensityMPositive : 0 < bulkDensityM)
    (_coordinationOMPositive : 0 < coordinationOM)
    (_coordinationMPositive : 0 < coordinationM)
    (_geometricFactorOMGTOne : 1 < geometricFactorOM)
    (_geometricFactorMGTOne : 1 < geometricFactorM)
    (_packingDenominatorOMNonzero :
      coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM ≠ 0)
    (_packingDenominatorMNonzero :
      coordinationM + 2 * Real.sqrt 3 * geometricFactorM ≠ 0)
    (_conservativeBulkDenominatorNonzero :
      som / bulkDensityOM + (1 - som) / bulkDensityM ≠ 0)
    (_grainScaleBulkDenominatorNonzero :
      som / (particleDensityOM * coordinationOM /
          (coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM)) +
        (1 - som) / (particleDensityM * coordinationM /
          (coordinationM + 2 * Real.sqrt 3 * geometricFactorM)) ≠ 0)
    (gfModifiedConstituentOM :
      bulkDensityOM = particleDensityOM * coordinationOM /
        (coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM))
    (gfModifiedConstituentM :
      bulkDensityM = particleDensityM * coordinationM /
        (coordinationM + 2 * Real.sqrt 3 * geometricFactorM))
    (conservativeEq2 :
      porosity = 1 -
        (som / particleDensityOM + (1 - som) / particleDensityM) /
          (som / bulkDensityOM + (1 - som) / bulkDensityM)) :
    porosity = 1 -
      (som / particleDensityOM + (1 - som) / particleDensityM) /
        (som / (particleDensityOM * coordinationOM /
            (coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM)) +
          (1 - som) / (particleDensityM * coordinationM /
            (coordinationM + 2 * Real.sqrt 3 * geometricFactorM))) := by
  rw [conservativeEq2, gfModifiedConstituentOM, gfModifiedConstituentM]

#print axioms paper_eq5_porosity_of_imported_eq4
#print axioms paper_eq6_bulk_density_of_imported_eq4
#print axioms paper_eq7_porosity_of_gf_modified_conservative_eq2

end GeoLean.Dynamics.SoilGrainScaleClosure
