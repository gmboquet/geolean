import GeoLean.Oil.R04.ProducedWaterCarbonSource
import GeoLean.Language.V1.Parser

/-! Controlled original-wire examples on a manufactured vessel. The gas
route swap preserves the shared balance and violates the separate vent limit. -/
namespace GeoLean.OilR04OriginalControls

open GeoLean.Oil.R03.WellControlVolumes
open GeoLean.Oil.R04.ProducedWaterCarbon GeoLean.Oil.R04.ProducedWaterCarbonSource
open GeoLean.Wire.Fields

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

private def bytes := GeoLean.Language.V1.Parser.utf8Bytes

private def nominalDocs : Documents :=
  ⟨bytes (include_str "../../fixtures/oil_r04_produced_water/nominal-registration.json"),
   bytes (include_str "../../fixtures/oil_r04_produced_water/nominal-trace.json"),
   bytes (include_str "../../fixtures/oil_r04_produced_water/nominal-projection.json")⟩

private def swappedDocs : Documents :=
  ⟨bytes (include_str "../../fixtures/oil_r04_produced_water/swapped-registration.json"),
   bytes (include_str "../../fixtures/oil_r04_produced_water/swapped-trace.json"),
   bytes (include_str "../../fixtures/oil_r04_produced_water/swapped-projection.json")⟩

private def selected (registration trace : String) : Selection :=
  ⟨registration, ⟨"sha256:5ed373d9321a465d36b492b6790c87630687d31773e8745f7a7b9f74e435ae4d",
    "sha256:a6bb512b85d164a71970e12dc0f541782426420d98d41a3175a55e50fdeed00e", trace⟩⟩

private def nominalSelection : Selection :=
  selected "sha256:a06646d499bb1d20056f0f7cd1debb2e50a45729e12db9380af93fc4acc08725"
    "sha256:282507e0e9bb792b22424a156d973ee4aa721776e390edf91a6c188865694b04"

private def swappedSelection : Selection :=
  selected "sha256:cd135bc31aeea30a5e56987e2b31a9f4700d188a062ba740cc6961f726b1f77c"
    "sha256:22a7a2d12ddbe3fa2cab9a77a5caa16b16c8a03b2ab6bcea13fa2d6cc4bbb74d"

private def scope : Scope :=
  ⟨"constructed-site", "bench-degasser", "local", "trial", "metered-liquid", "dry-moles",
    "liquid-stock", "gas-stock"⟩

private def window : Window := ⟨0, 600, by decide +kernel⟩

private def support (name : String) : Support := ⟨"port-" ++ name, "meter-" ++ name, "assay-" ++ name⟩

private def register (selection : Selection) : Registration :=
  ⟨scope, window, 3/250, ⟨support "feed", support "discharged", support "vented", support "recovered"⟩,
    ⟨0, 5, 1⟩, selection.originals⟩

private def lane (name : String) (carrier analyte : ℚ) : Lane :=
  ⟨support name, ⟨Band.point carrier, some (Band.point analyte)⟩⟩

private def trace (selection : Selection) (reversed : Bool) : Trace :=
  ⟨scope, window, selection.originals.model, selection.originals.calibration,
   ⟨Band.point 2, Band.point 1⟩, ⟨Band.point 3, Band.point 2⟩,
   ⟨lane "feed" 10 1, lane "discharged" 10 (1/2),
    if reversed then lane "vented" 200 1 else lane "vented" 100 (1/2),
    if reversed then lane "recovered" 100 (1/2) else lane "recovered" 200 1⟩⟩

private def nominal := project nominalSelection (register nominalSelection) (trace nominalSelection false)
private def swapped := project swappedSelection (register swappedSelection) (trace swappedSelection true)

private theorem nominalRegistration :
    decodeBytes decodeRegistration nominalDocs.registration wireLimits = some (register nominalSelection) := by
  decide +kernel

private theorem nominalTrace :
    decodeBytes decodeTrace nominalDocs.trace wireLimits = some (trace nominalSelection false) := by
  decide +kernel

private theorem nominalProjection :
    decodeBytes decodeResult nominalDocs.result wireLimits = some nominal := by
  decide +kernel

private theorem swappedRegistration :
    decodeBytes decodeRegistration swappedDocs.registration wireLimits = some (register swappedSelection) := by
  decide +kernel

private theorem swappedTrace :
    decodeBytes decodeTrace swappedDocs.trace wireLimits = some (trace swappedSelection true) := by
  decide +kernel

private theorem swappedProjection :
    decodeBytes decodeResult swappedDocs.result wireLimits = some swapped := by
  decide +kernel

def nominalChecked : Checked nominalSelection nominalDocs :=
  ⟨register nominalSelection, trace nominalSelection false, nominal, nominalRegistration, nominalTrace,
    nominalProjection, by decide +kernel, rfl⟩

def swappedChecked : Checked swappedSelection swappedDocs :=
  ⟨register swappedSelection, trace swappedSelection true, swapped, swappedRegistration, swappedTrace,
    swappedProjection, by decide +kernel, rfl⟩

theorem original_nominal_projection :
    replay nominalSelection nominalDocs = some nominalChecked ∧
      nominalChecked.result.receiver.load = Band.point 5 ∧ nominalChecked.result.decision = .within :=
  ⟨replay_eq_some nominalChecked, by decide +kernel, by decide +kernel⟩

theorem original_swapped_vent_is_adverse :
    replay swappedSelection swappedDocs = some swappedChecked ∧
      swappedChecked.result.residual = Band.point 0 ∧
      swappedChecked.result.balanceDecision = .within ∧
      swappedChecked.result.dischargeDecision = .within ∧
      swappedChecked.result.ventDecision = .outside ∧ swappedChecked.result.decision = .outside :=
  ⟨replay_eq_some swappedChecked, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem stale_registration_does_not_bind_new_trace :
    replay nominalSelection swappedDocs = none := by
  apply replay_refuses_unadmitted_trace swappedRegistration swappedTrace swappedProjection
  decide +kernel

theorem only_quantified_zero_allows_missing_assay :
    (⟨Band.point 0, none⟩ : Measurement).Admitted true ∧
      (⟨Band.point 0, none⟩ : Measurement).load (3/250) = Band.point 0 ∧
      ¬(⟨⟨0, 1⟩, none⟩ : Measurement).Admitted true := by decide +kernel

theorem straddled_vent_limit_remains_unresolved :
    decideMaximum ⟨3/5, 6/5⟩ 1 = .unresolved := by decide +kernel

#print axioms positive_carrier_recovers_load
#print axioms zero_carrier_zero_load
#print axioms lane_load_enclosed
#print axioms residual_enclosed
#print axioms internal_exchange_cancels
#print axioms within_maximum_sound
#print axioms outside_maximum_sound
#print axioms replay_eq_some
#print axioms receiver_projection_on_discharge
#print axioms original_nominal_projection
#print axioms original_swapped_vent_is_adverse
#print axioms stale_registration_does_not_bind_new_trace
#print axioms only_quantified_zero_allows_missing_assay
#print axioms straddled_vent_limit_remains_unresolved

end GeoLean.OilR04OriginalControls
