import Mathlib.Tactic

/-!
# Soil conservative mixing, bounded to Eqs. (1)–(2)

Robinson et al., *Analytical modelling of soil porosity and bulk density
across the soil organic matter and land-use continuum*, Scientific Reports
12, 7085 (2022), DOI `10.1038/s41598-022-11099-7`; main PDF SHA-256
`19daf389f0a704fc514880cae86eac9d2b02aabb41760fa19ae5e2a97d1ffefb`
and original supplementary DOCX SHA-256
`08c3e646467a85846f13d9f3527a8a1ddd930b35512292fed2213227e0a08006`.

The main-text anchors are physical page 4, Eqs. (1)–(2). The supplementary
anchors are Section 3.0, Eqs. S1–S16: S9 defines a constituent mass fraction,
S11 substitutes SOM and `1 - SOM`, S13 defines porosity, S14 applies the same
harmonic mass-fraction mixture to particle density, and S15–S16 combine the
two densities. The main text points to “SI Sect. 2.0”, but the recovered
supplement places the detailed derivation under Section 3.0; Section 2.0 is
the conceptual preface.

The formal premises make both kinds of volume addition explicit. Constituent
bulk volumes are `M / ρ_b`; constituent solid volumes are `M / ρ_s`. SOM is
the dry organic mass divided by total dry solids mass, and the mineral mass
fraction is its complement. Positive endmember densities and all relevant
nonzero volume and mixture denominators are stated explicitly. These are
algebraic consequences of bookkeeping, not empirical validation.

Printed Eq. (8), its coordination-number inversion, physical porosity bounds,
calibration, and observational performance are outside this module. In
particular, no printed operator in Eq. (8) is corrected or resolved here.
-/

namespace GeoLean.Dynamics.SoilConservativeMixing

/-- Shared supplementary S1–S10 bookkeeping: mass-fraction-weighted harmonic
mixing follows from constituent volumes `V_X = M_X / ρ_X`, `V_Y = M_Y / ρ_Y`,
and additive total volume. The composition bounds and mass-conservation
premise record the source domain even where the algebra does not use them. -/
theorem harmonic_density_of_mass_volume_bookkeeping
    (fraction totalMass massX massY totalVolume volumeX volumeY
      density densityX densityY : ℝ)
    (_fractionNonnegative : 0 ≤ fraction)
    (_fractionLeOne : fraction ≤ 1)
    (totalMassPositive : 0 < totalMass)
    (densityXPositive : 0 < densityX)
    (densityYPositive : 0 < densityY)
    (_totalVolumeNonzero : totalVolume ≠ 0)
    (_mixtureDenominatorNonzero :
      fraction / densityX + (1 - fraction) / densityY ≠ 0)
    (_massConservation : totalMass = massX + massY)
    (massXBookkeeping : massX = fraction * totalMass)
    (massYBookkeeping : massY = (1 - fraction) * totalMass)
    (additiveVolume : totalVolume = volumeX + volumeY)
    (volumeXBookkeeping : volumeX = massX / densityX)
    (volumeYBookkeeping : volumeY = massY / densityY)
    (densityBookkeeping : density = totalMass / totalVolume) :
    density = 1 / (fraction / densityX + (1 - fraction) / densityY) := by
  rw [densityBookkeeping, additiveVolume, volumeXBookkeeping,
    volumeYBookkeeping, massXBookkeeping, massYBookkeeping]
  field_simp [ne_of_gt totalMassPositive, ne_of_gt densityXPositive,
    ne_of_gt densityYPositive, _mixtureDenominatorNonzero]

/-- Main-text Eq. (1), equivalently supplementary Eq. S11, from explicit dry
solid masses and additive constituent bulk volumes. -/
theorem paper_eq1_bulk_density_of_mass_volume_bookkeeping
    (som totalMass organicMass mineralMass totalVolume organicVolume mineralVolume
      bulkDensity bulkDensityOM bulkDensityM : ℝ)
    (somNonnegative : 0 ≤ som)
    (somLeOne : som ≤ 1)
    (totalMassPositive : 0 < totalMass)
    (bulkDensityOMPositive : 0 < bulkDensityOM)
    (bulkDensityMPositive : 0 < bulkDensityM)
    (totalVolumeNonzero : totalVolume ≠ 0)
    (bulkMixtureDenominatorNonzero :
      som / bulkDensityOM + (1 - som) / bulkDensityM ≠ 0)
    (massConservation : totalMass = organicMass + mineralMass)
    (organicMassFraction : organicMass = som * totalMass)
    (mineralMassFraction : mineralMass = (1 - som) * totalMass)
    (additiveBulkVolume : totalVolume = organicVolume + mineralVolume)
    (organicBulkVolumeBookkeeping : organicVolume = organicMass / bulkDensityOM)
    (mineralBulkVolumeBookkeeping : mineralVolume = mineralMass / bulkDensityM)
    (bulkDensityBookkeeping : bulkDensity = totalMass / totalVolume) :
    bulkDensity = 1 / (som / bulkDensityOM + (1 - som) / bulkDensityM) := by
  exact harmonic_density_of_mass_volume_bookkeeping
    som totalMass organicMass mineralMass totalVolume organicVolume mineralVolume
    bulkDensity bulkDensityOM bulkDensityM somNonnegative somLeOne
    totalMassPositive bulkDensityOMPositive bulkDensityMPositive
    totalVolumeNonzero bulkMixtureDenominatorNonzero massConservation
    organicMassFraction mineralMassFraction additiveBulkVolume
    organicBulkVolumeBookkeeping mineralBulkVolumeBookkeeping
    bulkDensityBookkeeping

/-- Supplementary Eq. S14 from the same mass/volume bookkeeping applied to
constituent solid volumes and intrinsic particle densities. -/
theorem paper_eq14_particle_density_of_mass_volume_bookkeeping
    (som totalMass organicMass mineralMass totalSolidVolume
      organicSolidVolume mineralSolidVolume
      particleDensity particleDensityOM particleDensityM : ℝ)
    (somNonnegative : 0 ≤ som)
    (somLeOne : som ≤ 1)
    (totalMassPositive : 0 < totalMass)
    (particleDensityOMPositive : 0 < particleDensityOM)
    (particleDensityMPositive : 0 < particleDensityM)
    (totalSolidVolumeNonzero : totalSolidVolume ≠ 0)
    (particleMixtureDenominatorNonzero :
      som / particleDensityOM + (1 - som) / particleDensityM ≠ 0)
    (massConservation : totalMass = organicMass + mineralMass)
    (organicMassFraction : organicMass = som * totalMass)
    (mineralMassFraction : mineralMass = (1 - som) * totalMass)
    (additiveSolidVolume :
      totalSolidVolume = organicSolidVolume + mineralSolidVolume)
    (organicSolidVolumeBookkeeping :
      organicSolidVolume = organicMass / particleDensityOM)
    (mineralSolidVolumeBookkeeping :
      mineralSolidVolume = mineralMass / particleDensityM)
    (particleDensityBookkeeping :
      particleDensity = totalMass / totalSolidVolume) :
    particleDensity =
      1 / (som / particleDensityOM + (1 - som) / particleDensityM) := by
  exact harmonic_density_of_mass_volume_bookkeeping
    som totalMass organicMass mineralMass totalSolidVolume
    organicSolidVolume mineralSolidVolume particleDensity particleDensityOM
    particleDensityM somNonnegative somLeOne totalMassPositive
    particleDensityOMPositive particleDensityMPositive totalSolidVolumeNonzero
    particleMixtureDenominatorNonzero massConservation organicMassFraction
    mineralMassFraction additiveSolidVolume organicSolidVolumeBookkeeping
    mineralSolidVolumeBookkeeping particleDensityBookkeeping

/-- Main-text Eq. (2), equivalently supplementary Eq. S16, from the explicit
mass and volume premises for both bulk and particle densities together with
the porosity definition in supplementary Eq. S13. -/
theorem paper_eq2_porosity_of_mass_volume_bookkeeping
    (som totalMass organicMass mineralMass totalVolume organicVolume mineralVolume
      totalSolidVolume organicSolidVolume mineralSolidVolume
      bulkDensity particleDensity bulkDensityOM bulkDensityM
      particleDensityOM particleDensityM porosity : ℝ)
    (somNonnegative : 0 ≤ som)
    (somLeOne : som ≤ 1)
    (totalMassPositive : 0 < totalMass)
    (bulkDensityOMPositive : 0 < bulkDensityOM)
    (bulkDensityMPositive : 0 < bulkDensityM)
    (particleDensityOMPositive : 0 < particleDensityOM)
    (particleDensityMPositive : 0 < particleDensityM)
    (totalVolumeNonzero : totalVolume ≠ 0)
    (totalSolidVolumeNonzero : totalSolidVolume ≠ 0)
    (bulkMixtureDenominatorNonzero :
      som / bulkDensityOM + (1 - som) / bulkDensityM ≠ 0)
    (particleMixtureDenominatorNonzero :
      som / particleDensityOM + (1 - som) / particleDensityM ≠ 0)
    (massConservation : totalMass = organicMass + mineralMass)
    (organicMassFraction : organicMass = som * totalMass)
    (mineralMassFraction : mineralMass = (1 - som) * totalMass)
    (additiveBulkVolume : totalVolume = organicVolume + mineralVolume)
    (organicBulkVolumeBookkeeping : organicVolume = organicMass / bulkDensityOM)
    (mineralBulkVolumeBookkeeping : mineralVolume = mineralMass / bulkDensityM)
    (additiveSolidVolume :
      totalSolidVolume = organicSolidVolume + mineralSolidVolume)
    (organicSolidVolumeBookkeeping :
      organicSolidVolume = organicMass / particleDensityOM)
    (mineralSolidVolumeBookkeeping :
      mineralSolidVolume = mineralMass / particleDensityM)
    (bulkDensityBookkeeping : bulkDensity = totalMass / totalVolume)
    (particleDensityBookkeeping :
      particleDensity = totalMass / totalSolidVolume)
    (porosityDefinition : porosity = 1 - bulkDensity / particleDensity) :
    porosity = 1 -
      (som / particleDensityOM + (1 - som) / particleDensityM) /
        (som / bulkDensityOM + (1 - som) / bulkDensityM) := by
  have bulkMixture := paper_eq1_bulk_density_of_mass_volume_bookkeeping
    som totalMass organicMass mineralMass totalVolume organicVolume mineralVolume
    bulkDensity bulkDensityOM bulkDensityM somNonnegative somLeOne
    totalMassPositive bulkDensityOMPositive bulkDensityMPositive
    totalVolumeNonzero bulkMixtureDenominatorNonzero massConservation
    organicMassFraction mineralMassFraction additiveBulkVolume
    organicBulkVolumeBookkeeping mineralBulkVolumeBookkeeping
    bulkDensityBookkeeping
  have particleMixture := paper_eq14_particle_density_of_mass_volume_bookkeeping
    som totalMass organicMass mineralMass totalSolidVolume
    organicSolidVolume mineralSolidVolume particleDensity particleDensityOM
    particleDensityM somNonnegative somLeOne totalMassPositive
    particleDensityOMPositive particleDensityMPositive totalSolidVolumeNonzero
    particleMixtureDenominatorNonzero massConservation organicMassFraction
    mineralMassFraction additiveSolidVolume organicSolidVolumeBookkeeping
    mineralSolidVolumeBookkeeping particleDensityBookkeeping
  rw [porosityDefinition, bulkMixture, particleMixture]
  field_simp [bulkMixtureDenominatorNonzero, particleMixtureDenominatorNonzero]

#print axioms harmonic_density_of_mass_volume_bookkeeping
#print axioms paper_eq1_bulk_density_of_mass_volume_bookkeeping
#print axioms paper_eq14_particle_density_of_mass_volume_bookkeeping
#print axioms paper_eq2_porosity_of_mass_volume_bookkeeping

end GeoLean.Dynamics.SoilConservativeMixing
