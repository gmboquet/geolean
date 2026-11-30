import GeoLean.Language.V1.CatchmentBudgetOriginals

/-! Project the emitted SciCert value onto the original-byte catchment
accounting result. Output quantities use the runtime's SI dimension tensor. -/
namespace GeoLean.Language.V1.CatchmentBudgetOutput

open GeoLean.Wire GeoLean.Language.V1.CatchmentBudgetOriginals

private def volumeValue? (value : Value) : Option Rat := do
  let rows ← Fields.object? ["kind", "value", "dimension"] value
  Fields.field? rows "kind" >>= Fields.literal? "quantity"
  let dimension ← Fields.field? rows "dimension" >>= Fields.array? (Fields.natural? 7)
  guard (dimension = [3, 0, 0, 0, 0, 0, 0])
  Fields.field? rows "value" >>= Fields.rational? 192

private def outputVolumeAt (rows : Object) (role : String) : Option Rat :=
  Fields.field? rows role >>= volumeValue?

private def outputOptionalVolume? (value : Value) : Option (Option Rat) := do
  match ← variant? "ReportedVolume" value with
  | ("Missing", []) => return none
  | ("Known", [amount]) => return some (← volumeValue? amount)
  | _ => none

private def outputFluxes? (value : Value) : Option (List (String × Option Rat)) := do
  let names := fluxRoles.map Prod.fst
  let rows ← record? "FluxRecord" names value
  names.mapM fun name => do
    return (name, ← Fields.field? rows name >>= outputOptionalVolume?)

private def balance? (value : Value) : Option Balance := do
  match ← variant? "RawBudgetOutcome" value with
  | ("Unadjusted", [budget]) =>
    let rows ← record? "RawBalance" ["opening_storage", "filed_closing_storage", "fluxes",
      "implied_closing_storage", "unadjusted_residual", "implied_storage_nonnegative"] budget
    return .unadjusted (← outputVolumeAt rows "implied_closing_storage")
      (← outputVolumeAt rows "unadjusted_residual") (← boolAt rows "implied_storage_nonnegative")
  | ("MissingFluxes", [flux]) =>
    let rows ← outputFluxes? flux
    let names := rows.filterMap fun (name, amount) => if amount.isNone then some name else none
    return .missingFluxes names
  | ("InvalidFluxes", [flux]) =>
    let rows ← outputFluxes? flux
    let names := rows.filterMap fun (name, amount) =>
      if name != "net_boundary_inflow" && (amount.map (fun q => decide (q < 0))).getD false
      then some name else none
    return .invalidFluxes names
  | _ => none

private def comparison? (value : Value) : Option Comparison := do
  match ← variant? "ReadoutOutcome" value with
  | ("UnmatchedReadout", []) => return .unmatchedReadout
  | ("SensorGap", []) => return .sensorGap
  | ("NotMeasured", []) => return .notMeasured
  | ("InvalidBand", []) => return .invalidBand
  | ("NoIssuedValue", []) => return .noIssuedValue
  | ("Compared", [comparison]) =>
    let rows ← record? "HeldVolumeComparison" ["filed", "held", "signed_error", "within_held"] comparison
    let held ← recordAt rows "held" "VolumeBand" ["lower", "upper"]
    let error ← recordAt rows "signed_error" "VolumeBand" ["lower", "upper"]
    return .compared (← outputVolumeAt rows "filed") (← outputVolumeAt held "lower")
      (← outputVolumeAt held "upper") (← outputVolumeAt error "lower")
      (← outputVolumeAt error "upper") (← boolAt rows "within_held")
  | _ => none

private def held? (value : Value) : Option Held := do
  match ← variant? "HeldOutcome" value with
  | ("ChangedCondition", []) => return .changedCondition
  | ("UnmatchedCatchment", []) => return .unmatchedCatchment
  | ("ReusedMeasurement", []) => return .reusedMeasurement
  | ("Compared", [comparison]) =>
    let rows ← record? "HeldComparisons" ["closing_storage", "discharge"] comparison
    return .compared (← Fields.field? rows "closing_storage" >>= comparison?)
      (← Fields.field? rows "discharge" >>= comparison?)
  | _ => none

/-- Recover the exact arithmetic and comparison verdict carried by the runtime value. -/
def project? (value : Value) : Option Outcome := do
  match ← variant? "WaterOutcome" value with
  | ("InvalidSelection", []) => return .invalidSelection
  | ("UnqualifiedIssue", []) => return .unqualifiedIssue
  | ("Assessed", [result]) =>
    let rows ← record? "WaterAssessment" ["raw_budget", "held"] result
    return .assessed (← Fields.field? rows "raw_budget" >>= balance?)
      (← Fields.field? rows "held" >>= held?)
  | _ => none

end GeoLean.Language.V1.CatchmentBudgetOutput
