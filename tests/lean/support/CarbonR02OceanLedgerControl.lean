import CarbonR02OceanLedger

/-! The reported local closing rows are held fixed while only carbon-13
on surface-to-deep circulation changes. Its opposite local effects cancel
in the ocean-wide inventory. -/
namespace GeoLean.CarbonR02OceanControl

open GeoLean.Carbon.R02.OceanLedger GeoLean.CarbonR02OceanFixture

def changed : Transfer := { transfers with surfaceToDeep := { transfers.surfaceToDeep with carbon13 := 0 } }

theorem changed_local_isotope_preserves_global_inventory :
    (advance opening changed).inventory = closing.inventory ∧
      (advance opening changed).surfaceDissolved.carbon13 = 23 / 20 ∧
      (advance opening changed).deepDissolved.carbon13 = 2 := by decide +kernel

theorem local_isotope_substitution_refused :
    accepts scope scope opening changed closing = false := by decide +kernel

#print axioms changed_local_isotope_preserves_global_inventory
#print axioms local_isotope_substitution_refused

end GeoLean.CarbonR02OceanControl
