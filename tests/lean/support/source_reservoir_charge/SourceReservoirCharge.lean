import GeoLean.Coupling.SourceReservoirCharge

namespace GeoLean.SourceReservoirChargeFixture

open GeoLean.Coupling.SourceReservoirCharge

-- Version geolean-source-reservoir-charge-fixture/1, projected from geological-cell-v1.json.
def original : Selection where
  support := {
    chronology := ⟨"sha256:7fde4e6a91b2127ed7821ae4509f90ecf17dd94c8878bcafc8233984d7bb673f", 185⟩
    supply := ⟨"sha256:3449d59dbfe0535485ffc8ab369c5f8dc9275d242a0113e58f201405a949a2d5", 65⟩
    heat := ⟨"sha256:9175435775344aecfb86f3282b46631852fd0b8b3209f0d2ea767b26f0d3085e", 82⟩
    law := ⟨"sha256:225ac6402c121cf45bd21d96ca6bc394dbd7dbdd48f49e662bd3812bc1ea4d9e", 266⟩
    timeGeology := ⟨"sha256:5271cbb5e6b8706b3a61dd063922eb9fab2e7ecf09b8f8b66ed3f24bb7422fb7", 207⟩
    protocol := ⟨"sha256:167bc8cd42fa84915d4922c5d8b2f5bc348bda4451e1319ee996e5fba1714bf5", 345⟩
    request := ⟨"sha256:d4e360dbc2bb20e4d24cca86b4ec808e14b31de0695d11ec429cdd40d4ce6571", 175⟩
    reservoirInput := ⟨"sha256:883286c5311834027a5730b276d73d2f8551cb2c55cb2ad2e6a5802616d62840", 288⟩
    extractionInput := ⟨"sha256:aee8176bdcd69da71ebcd6afd766d92415a9966bbd353c97ffdc2a529854d3df", 272⟩
    history := "synthetic-history"
    calibrationCell := 7
    parameters := (1 / 3, 2 / 5)
  }
  ages := {
    depositionAge := 100
    trapAge := 90
    sealAge := 85
    chargeAge := 80
    checkpointAge := 70
  }
  sourceCarbon := 100
  oil := {
    share := 3 / 5
    converted := 1 / 2
    expelled := 4 / 5
    migrationSurvival := 3 / 4
    trapCapture := 2 / 3
    carryOver := 4 / 5
    capacity := 10
  }
  gas := {
    share := 1 / 4
    converted := 2 / 5
    expelled := 1
    migrationSurvival := 1 / 2
    trapCapture := 4 / 5
    carryOver := 3 / 4
    capacity := 6
  }

def oil : Charge := original.oil.charge original.sourceCarbon
def gas : Charge := original.gas.charge original.sourceCarbon

theorem original_geological_support_accepted : (check original original).isSome = true := by
  decide +kernel

theorem retained_oil_gas_and_exclusive_losses :
    original.unallocated = 15 ∧
    oil.generated = 30 ∧ oil.remainingSource = 30 ∧ oil.spilled = 2 ∧ oil.retained = 8 ∧ oil.losses = 22 ∧
    gas.generated = 10 ∧ gas.remainingSource = 15 ∧ gas.spilled = 0 ∧ gas.retained = 3 ∧ gas.losses = 7 := by
  decide +kernel

theorem exact_shared_cell_loss_enclosure : 20 ≤ oil.losses ∧ oil.losses ≤ 24 := by
  have lower : max (18 : ℚ) (29 - 9) = 20 := by decide +kernel
  have upper : min (26 : ℚ) (31 - 7) = 24 := by decide +kernel
  simpa only [oil, lower, upper] using
    original.oil.losses_in_intersection original.sourceCarbon 18 26 29 31 7 9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms original_geological_support_accepted
#print axioms retained_oil_gas_and_exclusive_losses
#print axioms exact_shared_cell_loss_enclosure

end GeoLean.SourceReservoirChargeFixture
