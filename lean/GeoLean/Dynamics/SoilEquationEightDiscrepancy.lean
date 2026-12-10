import GeoLean.Dynamics.SoilGrainScaleClosure

/-!
# Printed soil Eq. (8) product-versus-sum discrepancy

Ruehlmann and Körschens, Scientific Reports 12, 7085 (2022), DOI
`10.1038/s41598-022-11099-7`; physical page 5, Eq. (8), and physical page 9,
the coordination-number inversion. The original PDF SHA-256 is
`19daf389f0a704fc514880cae86eac9d2b02aabb41760fa19ae5e2a97d1ffefb`.

The direct-substitution form is kept separate from the printed equation. The
printed final mineral packing bracket is `z_M * (2 * sqrt 3 * GF_M)`, whereas
substituting the GF-modified Eq. (6) into conservative Eq. (1) requires
`z_M + 2 * sqrt 3 * GF_M`. A parameter assignment inside the source's stated
positive-density, positive-coordination, `GF > 1`, and `0 ≤ SOM ≤ 1` regime
proves that the two forms differ. This does not propose an erratum or validate
the page-9 inversion.
-/

namespace GeoLean.Dynamics.SoilEquationEightDiscrepancy

noncomputable section

/-- The bulk-density denominator obtained by direct substitution of the two
GF-modified constituent densities into conservative Eq. (1). -/
def directSubstitutionBulkDensity
    (som particleDensityOM particleDensityM coordinationOM coordinationM
      geometricFactorOM geometricFactorM : ℝ) : ℝ :=
  particleDensityM * coordinationM * particleDensityOM * coordinationOM /
    (som * particleDensityM * coordinationM *
        (coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM) +
      (1 - som) * particleDensityOM * coordinationOM *
        (coordinationM + 2 * Real.sqrt 3 * geometricFactorM))

/-- The bulk-density expression printed as Eq. (8), retaining the product in
its final mineral packing bracket exactly. -/
def printedEquationEightBulkDensity
    (som particleDensityOM particleDensityM coordinationOM coordinationM
      geometricFactorOM geometricFactorM : ℝ) : ℝ :=
  particleDensityM * coordinationM * particleDensityOM * coordinationOM /
    (som * particleDensityM * coordinationM *
        (coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM) +
      (1 - som) * particleDensityOM * coordinationOM *
        (coordinationM * (2 * Real.sqrt 3 * geometricFactorM)))

/-- Direct substitution of the GF-modified constituent Eq. (6) into
conservative Eq. (1) gives the sum-bracket form, not the printed product. -/
theorem directSubstitutionBulkDensity_of_conservative_mixing
    (som particleDensityOM particleDensityM bulkDensityOM bulkDensityM
      coordinationOM coordinationM geometricFactorOM geometricFactorM : ℝ)
    (particleDensityOMNonzero : particleDensityOM ≠ 0)
    (particleDensityMNonzero : particleDensityM ≠ 0)
    (coordinationOMNonzero : coordinationOM ≠ 0)
    (coordinationMNonzero : coordinationM ≠ 0)
    (_packingDenominatorOMNonzero :
      coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM ≠ 0)
    (_packingDenominatorMNonzero :
      coordinationM + 2 * Real.sqrt 3 * geometricFactorM ≠ 0)
    (_mixtureDenominatorNonzero :
      som / bulkDensityOM + (1 - som) / bulkDensityM ≠ 0)
    (_directDenominatorNonzero :
      som * particleDensityM * coordinationM *
          (coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM) +
        (1 - som) * particleDensityOM * coordinationOM *
          (coordinationM + 2 * Real.sqrt 3 * geometricFactorM) ≠ 0)
    (gfModifiedConstituentOM :
      bulkDensityOM = particleDensityOM * coordinationOM /
        (coordinationOM + 2 * Real.sqrt 3 * geometricFactorOM))
    (gfModifiedConstituentM :
      bulkDensityM = particleDensityM * coordinationM /
        (coordinationM + 2 * Real.sqrt 3 * geometricFactorM)) :
    1 / (som / bulkDensityOM + (1 - som) / bulkDensityM) =
      directSubstitutionBulkDensity som particleDensityOM particleDensityM
        coordinationOM coordinationM geometricFactorOM geometricFactorM := by
  rw [gfModifiedConstituentOM, gfModifiedConstituentM] at _mixtureDenominatorNonzero ⊢
  unfold directSubstitutionBulkDensity
  field_simp [particleDensityOMNonzero, particleDensityMNonzero,
    coordinationOMNonzero, coordinationMNonzero,
    _packingDenominatorOMNonzero, _packingDenominatorMNonzero,
    _mixtureDenominatorNonzero, _directDenominatorNonzero]

/-- The printed product bracket and direct-substitution sum bracket differ at
`SOM = 0`, unit densities and coordination numbers, and both geometric factors
equal to `sqrt 3`. These parameters satisfy the source's algebraic regime. -/
theorem printed_equation_eight_ne_direct_substitution :
    printedEquationEightBulkDensity 0 1 1 1 1 (Real.sqrt 3) (Real.sqrt 3) ≠
      directSubstitutionBulkDensity 0 1 1 1 1 (Real.sqrt 3) (Real.sqrt 3) := by
  have hsqrt : 2 * Real.sqrt 3 * Real.sqrt 3 = 6 := by
    calc
      2 * Real.sqrt 3 * Real.sqrt 3 = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 6 := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  norm_num [printedEquationEightBulkDensity, directSubstitutionBulkDensity, hsqrt]

/-- The counterexample lies on the source's `GF > 1` branch as well as its
`0 ≤ SOM ≤ 1` composition domain. -/
theorem counterexample_satisfies_source_algebraic_regime :
    0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ 1 < Real.sqrt 3 ∧
      printedEquationEightBulkDensity 0 1 1 1 1 (Real.sqrt 3) (Real.sqrt 3) ≠
        directSubstitutionBulkDensity 0 1 1 1 1 (Real.sqrt 3) (Real.sqrt 3) := by
  refine ⟨by norm_num, by norm_num, ?_, printed_equation_eight_ne_direct_substitution⟩
  have hsqrt : Real.sqrt 1 < Real.sqrt 3 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using hsqrt

#print axioms directSubstitutionBulkDensity
#print axioms printedEquationEightBulkDensity
#print axioms directSubstitutionBulkDensity_of_conservative_mixing
#print axioms printed_equation_eight_ne_direct_substitution
#print axioms counterexample_satisfies_source_algebraic_regime

end
end GeoLean.Dynamics.SoilEquationEightDiscrepancy
