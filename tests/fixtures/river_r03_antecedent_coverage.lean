import GeoLean.RiverFormation.R03.AntecedentCoverage

namespace GeoLean.RiverFormation.R03.AntecedentCoverage.ClayBanks

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

def fiftyMetres : String := include_str "river_r03_antecedent_coverage/ground-50m.txt"
def twentyFiveMetres : String := include_str "river_r03_antecedent_coverage/ground-25m.txt"

theorem fifty_metres_exact_cells : check fiftyMetres 54 25 0 0 1350 = true := by decide +kernel
theorem twenty_five_metres_exact_cells : check twentyFiveMetres 108 50 0 0 5400 = true := by
  decide +kernel

theorem fifty_metres_ground_returns : FullGroundReturnCoverage fiftyMetres :=
  accepted_full_ground_return_coverage fifty_metres_exact_cells

theorem twenty_five_metres_ground_returns : FullGroundReturnCoverage twentyFiveMetres :=
  accepted_full_ground_return_coverage twenty_five_metres_exact_cells

end GeoLean.RiverFormation.R03.AntecedentCoverage.ClayBanks

#print axioms GeoLean.RiverFormation.R03.AntecedentCoverage.ClayBanks.fifty_metres_exact_cells
#print axioms GeoLean.RiverFormation.R03.AntecedentCoverage.ClayBanks.twenty_five_metres_exact_cells
#print axioms GeoLean.RiverFormation.R03.AntecedentCoverage.ClayBanks.fifty_metres_ground_returns
#print axioms GeoLean.RiverFormation.R03.AntecedentCoverage.ClayBanks.twenty_five_metres_ground_returns
