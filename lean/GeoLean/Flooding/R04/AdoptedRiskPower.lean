import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Risk and power applicability of a prospective Flooding R04 request.
The host measures the originals and authenticates the request and charter.
This check gives exact rational bounds on the selected design targets. -/
namespace GeoLean.Flooding.R04.AdoptedRiskPower

open GeoLean.Wire GeoLean.Wire.Fields

structure Original where
  contents : List UInt8
  measuredDigest : String

structure CharterLimits where
  maximumRisk : ℚ
  minimumPower : ℚ

structure Targets where
  familyAlpha : ℚ
  extremePower : ℚ
  noFloodPower : ℚ
  deriving DecidableEq

structure Request where
  charterPin : String
  designPin : String
  familyAlpha : ℚ
  targets : Targets

private def regime := "extreme_and_no_flood_events"

private def lookup? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def pin? : Value → Option String
  | .string value => if Graph.digestSyntax value then some value else none
  | _ => none

private def probability? (value : Value) : Option ℚ := do
  let q ← rational? 96 value
  guard (0 < q ∧ q < 1)
  return q

def decodeCharter (value : Value) : Option CharterLimits := do
  let profile ← lookup? value "case_profile_version_and_owner"
  literal? "FLOODING" (← lookup? profile "case_id")
  let criteria ← lookup? value "quantitative_error_risk_usefulness_and_power_thresholds"
  let cells ← lookup? criteria "cells" >>= array? (fun cell => do
    let .string name ← lookup? cell "regime_cell" | none
    return (name, cell))
  let [(_, cell)] := cells.filter (fun row => row.1 == regime) | none
  let risk ← lookup? cell "risk_and_power"
  return ⟨← lookup? risk "maximum_risk" >>= probability?,
    ← lookup? risk "minimum_power" >>= probability?⟩

def decodeDesign (value : Value) : Option Targets := do
  let fields ← object? ["format", "design", "minimum_independent_blocks", "minimum_power",
    "standardized_effect", "family_alpha"] value
  literal? "scicert-flooding-r04-power-design/1" (← field? fields "format")
  literal? "WHOLE_EVENT_DEPENDENCY_BLOCKS" (← field? fields "design")
  let powers ← field? fields "minimum_power" >>= object? ["EXTREME_CANDIDATE", "NO_FLOOD_CONTROL"]
  return ⟨← field? fields "family_alpha" >>= probability?,
    ← field? powers "EXTREME_CANDIDATE" >>= probability?,
    ← field? powers "NO_FLOOD_CONTROL" >>= probability?⟩

def decodeRequest (value : Value) : Option Request := do
  literal? "scicert-formal-proof-request/1" (← lookup? value "format")
  literal? "PROOF-REQUEST-PILOT-FLOODING-R04" (← lookup? value "task_id")
  literal? "PREPARED_SOURCE_SCOPE" (← lookup? value "status")
  literal? "FLOODING" (← lookup? value "case")
  literal? regime (← lookup? value "regime_cell")
  let contracts ← lookup? value "contracts"
  let analysis ← lookup? value "analysis"
  return ⟨← lookup? contracts "charter" >>= pin?,
    ← lookup? analysis "power_design_sha256" >>= pin?,
    ← lookup? analysis "family_alpha" >>= probability?,
    ← lookup? value "power_design" >>= decodeDesign⟩

structure Checked (selectedRequest : String) (request charter design : Original) (limits : Limits) where
  requested : Request
  adopted : CharterLimits
  targets : Targets
  requestDecoded : decodeBytes decodeRequest request.contents limits = some requested
  charterDecoded : decodeBytes decodeCharter charter.contents limits = some adopted
  designDecoded : decodeBytes decodeDesign design.contents limits = some targets
  requestPin : request.measuredDigest = selectedRequest
  charterPin : charter.measuredDigest = requested.charterPin
  designPin : design.measuredDigest = requested.designPin
  targetsMatch : requested.targets = targets
  analysisMatches : requested.familyAlpha = targets.familyAlpha
  riskCeiling : targets.familyAlpha ≤ adopted.maximumRisk
  extremeFloor : adopted.minimumPower ≤ targets.extremePower
  noFloodFloor : adopted.minimumPower ≤ targets.noFloodPower

/-- Check the same family risk and both stratum targets against the exact
request-selected charter and design. Block adequacy and achieved statistical
power are separate obligations. -/
def check (selectedRequest : String) (request charter design : Original) (limits : Limits) :
    Option (Checked selectedRequest request charter design limits) := do
  guard (Graph.digestSyntax selectedRequest)
  match req : decodeBytes decodeRequest request.contents limits,
        ch : decodeBytes decodeCharter charter.contents limits,
        des : decodeBytes decodeDesign design.contents limits with
  | some requested, some adopted, some targets =>
    if valid : request.measuredDigest = selectedRequest ∧
        charter.measuredDigest = requested.charterPin ∧ design.measuredDigest = requested.designPin ∧
        requested.targets = targets ∧ requested.familyAlpha = targets.familyAlpha ∧
        targets.familyAlpha ≤ adopted.maximumRisk ∧ adopted.minimumPower ≤ targets.extremePower ∧
        adopted.minimumPower ≤ targets.noFloodPower then
      some (by
        obtain ⟨requestPin, charterPin, designPin, targetsMatch, analysisMatches,
          riskCeiling, extremeFloor, noFloodFloor⟩ := valid
        exact ⟨requested, adopted, targets, req, ch, des, requestPin, charterPin, designPin,
          targetsMatch, analysisMatches, riskCeiling, extremeFloor, noFloodFloor⟩)
    else none
  | _, _, _ => none

theorem Checked.request_targets_obey_charter {selectedRequest request charter design limits}
    (result : Checked selectedRequest request charter design limits) :
    result.requested.familyAlpha ≤ result.adopted.maximumRisk ∧
    result.adopted.minimumPower ≤ result.requested.targets.extremePower ∧
    result.adopted.minimumPower ≤ result.requested.targets.noFloodPower := by
  rw [result.analysisMatches, result.targetsMatch]
  exact ⟨result.riskCeiling, result.extremeFloor, result.noFloodFloor⟩

#print axioms Checked.request_targets_obey_charter

end GeoLean.Flooding.R04.AdoptedRiskPower
