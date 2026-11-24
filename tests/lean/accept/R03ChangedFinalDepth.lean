import GeoLean.Flooding.R03.ChangedInputFixture

namespace GeoLean.R03ChangedFinalDepthFixture

open GeoLean.Flooding.R03.ChangedInputFixture

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem minimum_is_met_at_lower_bound :
    observe ⟨raw (include_str "../../../release/formal-handoffs/GL-PILOT-FLOODING-R03/fixtures/decrease-plan.json"),
      "sha256:9e49977cf314dc18a271e6d50e649246fe351acd2d9fddd737342cafe585f742"⟩ =
      .compared .meets (1/4) (1/2) := by
  decide +kernel

#print axioms minimum_is_met_at_lower_bound

end GeoLean.R03ChangedFinalDepthFixture
