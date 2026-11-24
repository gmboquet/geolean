import GeoLean.Flooding.R03.ChangedInputFixture

namespace GeoLean.R03ChangedFinalDepthNegativeFixture

open GeoLean.Flooding.R03.ChangedInputFixture

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem reversed_direction_is_adverse :
    observe ⟨raw (include_str "../../../release/formal-handoffs/GL-PILOT-FLOODING-R03/fixtures/increase-plan.json"),
      "sha256:561d07674d67dff1a598163ad6ee641c3ebf70731572dfcf542c7de99d023212"⟩ =
      .compared .misses (-1/2) (-1/4) := by
  decide +kernel

#print axioms reversed_direction_is_adverse

end GeoLean.R03ChangedFinalDepthNegativeFixture
