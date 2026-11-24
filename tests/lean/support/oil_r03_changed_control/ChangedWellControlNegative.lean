import ChangedWellControl

namespace GeoLean.ChangedWellControlFixture

open GeoLean.Oil.R03.ChangedWellControl

-- The adjusted pin identifies the substituted original in stale-liquid-rate-v1.json.
def altered : Selection :=
  { original with
    support := { original.support with changedOutput := ⟨"sha256:793f250b75034caf1abe3e585fd8ef60551473b1621a6d72beb38a9e4dd380e2", 265⟩ }
    changedEndpoints := original.changedEndpoints.modify 1 (fun endpoint =>
      { endpoint with liquidRate := 5 / 2 })
  }

theorem stale_liquid_rate_refused : (check original altered).isNone = true := by
  decide +kernel

theorem pressure_and_gas_still_match :
    altered.changedEndpoints.map Endpoints.pressure = original.changedEndpoints.map Endpoints.pressure ∧
    altered.changedEndpoints.map Endpoints.gasRate = original.changedEndpoints.map Endpoints.gasRate ∧
    altered.baseline = original.baseline ∧ altered.changed = original.changed ∧
    (altered.changedEndpoints[1]?).map Endpoints.liquidRate = some (5 / 2) := by
  decide +kernel

theorem stale_rate_refused_under_reselection : (check altered altered).isNone = true := by
  decide +kernel

#print axioms stale_liquid_rate_refused
#print axioms pressure_and_gas_still_match
#print axioms stale_rate_refused_under_reselection

end GeoLean.ChangedWellControlFixture
