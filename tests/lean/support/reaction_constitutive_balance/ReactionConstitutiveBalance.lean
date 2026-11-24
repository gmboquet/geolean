import GeoLean.Coupling.ReactionConstitutiveBalance

namespace GeoLean.ReactionConstitutiveBalanceFixture

open GeoLean.Coupling.ReactionConstitutiveBalance

-- Version geolean-reaction-constitutive-branch-fixture/1, projected from branch-tube-v1.json.
def original : Selection where
  support := {
    datum := ⟨"sha256:1901d1e649d9fd5c74fe25e7a821b145407e51f4d95419acc6596e520747b633", 37⟩
    model := ⟨"sha256:ad62902491e271bbf64bbd6c4a947efaf5acce92c9fb84953a9587145e56e587", 69⟩
    chart := ⟨"sha256:f6eb032cc235369f2a279efd48befc616e1811f20d3a1c233b89646d9010ad97", 161⟩
    law := ⟨"sha256:6602189b97d6591e7c91ff7c26807647c883b878fd582963c3d74fbe1e286d15", 202⟩
    balanceInputs := ⟨"sha256:998c733da889f2d836799883aea32a151955850906587b20cad67e4784f08284", 277⟩
    protocol := ⟨"sha256:13854072a28365a43f3813d23f44e11e8f2f9e1421d92f4b8cccfe0aadb03e67", 448⟩
    runRequest := ⟨"sha256:9c8121537aa71551631e8b483c18665c64bbf690378d3bc5d8c16f339eb87d8c", 203⟩
    trajectory := ⟨"sha256:e74dda7d5333a7281023fbab7443e4dc300de2867aca8482e3d266f16963feec", 185⟩
    request := ⟨"sha256:0513835f5dbaffcf97170b17084a1ede7d68fc9ae34e37c34a61116410dd3dfa", 253⟩
    material := "synthetic-matrix"
    controlVolume := "synthetic-cell"
    branch := .loading
    role := .baseline
    volume := 2
    start := 0
    finish := 10
  }
  domain := ⟨0, 1⟩
  initial := ⟨1 / 4, 1 / 3⟩
  final := ⟨2 / 3, 3 / 4⟩
  tube := [⟨1 / 4, 1 / 2⟩, ⟨1 / 2, 3 / 4⟩]
  mass := {
    stock := {
      intercept := 100
      slope := -6
    }
    inflow := ⟨1, 1⟩
    exported := ⟨3, 3⟩
  }
  energy := {
    stock := {
      intercept := 200
      slope := 12
    }
    inflow := ⟨8, 8⟩
    exported := ⟨3, 3⟩
  }

theorem exact_original_branch_admitted : (check original original).isSome = true := by
  decide +kernel

theorem distinct_mass_and_energy_change_ranges :
    original.mass.stock.changeRange original.initial original.final = ⟨-3, -2⟩ ∧
    original.energy.stock.changeRange original.initial original.final = ⟨4, 6⟩ := by
  decide +kernel

theorem exact_mass_energy_residual_bounds :
    original.mass.residualRange original.initial original.final = ⟨0, 1⟩ ∧
    original.energy.residualRange original.initial original.final = ⟨-1, 1⟩ := by
  decide +kernel

#print axioms exact_original_branch_admitted
#print axioms distinct_mass_and_energy_change_ranges
#print axioms exact_mass_energy_residual_bounds

end GeoLean.ReactionConstitutiveBalanceFixture
