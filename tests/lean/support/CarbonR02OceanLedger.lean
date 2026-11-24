import GeoLean.Carbon.R02.OceanLedger

/-! Exact synthetic circulation and two carbonate exchange pairs on one
registered time interval. Stocks and gross amounts are mol of carbon atoms. -/
namespace GeoLean.CarbonR02OceanFixture

open GeoLean.Carbon.R02.OceanLedger

def scope : Scope := ⟨"surface", "deep", "mol-carbon-atoms", 0, 1⟩

def opening : Stock := ⟨⟨10, 1⟩, ⟨2, 1 / 5⟩, ⟨20, 2⟩, ⟨4, 2 / 5⟩⟩

def transfers : Transfer :=
  ⟨⟨3, 3 / 10⟩, ⟨1, 1 / 10⟩, ⟨2, 1 / 5⟩, ⟨1, 1 / 20⟩,
    ⟨2, 1 / 5⟩, ⟨1, 1 / 10⟩, ⟨1, 1 / 10⟩, ⟨2, 1 / 5⟩⟩

def closing : Stock := ⟨⟨8, 17 / 20⟩, ⟨3, 3 / 10⟩, ⟨23, 23 / 10⟩, ⟨3, 3 / 10⟩⟩

theorem checked_exact_closing :
    accepts scope scope opening transfers closing = true := by decide +kernel

theorem exact_net_for_both_constituents :
    closing.inventory - opening.inventory = ⟨1, 3 / 20⟩ := by decide +kernel

theorem carbon13_directional_error_inherited :
    |(closing.inventory.carbon13 - opening.inventory.carbon13) -
      (19 / 100 - 3 / 50)| ≤ 1 / 100 + 1 / 100 :=
  checkedExternalRadius checked_exact_closing .carbon13
    (by decide +kernel) (by decide +kernel)

#print axioms checked_exact_closing
#print axioms exact_net_for_both_constituents
#print axioms carbon13_directional_error_inherited

end GeoLean.CarbonR02OceanFixture
