import WaterCarbonPrefix
import WaterCarbonPrefixNegative

open GeoLean.Coupling.WaterCarbonPrefix
open GeoLean.FEM.ConservativeCellTransfer
open GeoLean.WaterCarbonPrefixFixture
open scoped BigOperators

set_option pp.fullNames true

namespace GeoLean.WaterCarbonPrefixAudit

def checkedFixture : Checked support support weights width :=
  (check support support weights width).get original_support_accepted

theorem exact_fixture_prefixes (cut : Fin 3) :
    (prefixIntegral width cut (fun time =>
      ∑ receiver, weights.destinationVolume receiver * weights.remap (nominalWater time) receiver) =
      donorPrefix nominalWater cut) ∧
    (prefixIntegral width cut (fun time =>
      ∑ receiver, weights.destinationVolume receiver * weights.remap (nominalSedimentCarbon time) receiver) =
      donorPrefix nominalSedimentCarbon cut) :=
  ⟨checkedFixture.conserves_signed_prefix cut nominalWater,
    checkedFixture.conserves_signed_prefix cut nominalSedimentCarbon⟩

theorem exact_fixture_local_error (cut : Fin 3) :
    |receiverPrefix nominalWater 0 cut - prefixIntegral width cut reference| ≤
      prefixIntegral width cut radius :=
  checkedFixture.receiver_prefix_error cut 0 nominalWater reference radius
    (fun time donor _ => shared_response_and_local_radius.2.2.2.2 time donor)

private def responseRadius (time : Fin 2) : ℚ := if time.val = 0 then 1 else 2

private theorem fixtureResponseEnclosed :
    ∀ time donor, |sharedWaterResponse time donor - 0| ≤ responseRadius time := by
  decide +kernel

theorem shared_fixture_error_uses_one_signed_amplitude (amplitude : ℚ) (cut : Fin 3) :
    |receiverPrefix (fun time donor =>
      nominalWater time donor + amplitude * sharedWaterResponse time donor) 0 cut -
      (prefixIntegral width cut reference + amplitude * prefixIntegral width cut (fun _ => 0))| ≤
      prefixIntegral width cut radius + |amplitude| * prefixIntegral width cut responseRadius :=
  checkedFixture.receiver_shared_prefix_error cut 0 nominalWater sharedWaterResponse reference
    (fun _ => 0) radius responseRadius amplitude
    (fun time donor _ => shared_response_and_local_radius.2.2.2.2 time donor)
    (fun time donor _ => fixtureResponseEnclosed time donor)

#check @GeoLean.Coupling.WaterCarbonPrefix.check_accepts
#check @GeoLean.Coupling.WaterCarbonPrefix.Checked.conserves_signed_prefix
#check @GeoLean.Coupling.WaterCarbonPrefix.Checked.receiver_prefix_error
#check @GeoLean.Coupling.WaterCarbonPrefix.receiver_prefix_affine
#check @GeoLean.Coupling.WaterCarbonPrefix.Checked.receiver_shared_prefix_error
#check @GeoLean.WaterCarbonPrefixFixture.original_support_accepted
#check @GeoLean.WaterCarbonPrefixFixture.signed_nominal_prefixes
#check @GeoLean.WaterCarbonPrefixFixture.shared_response_and_local_radius
#check @GeoLean.WaterCarbonPrefixFixture.translated_clock_is_distinct
#check @GeoLean.WaterCarbonPrefixFixture.same_widths_foreign_clock_refused
#check @GeoLean.WaterCarbonPrefixAudit.exact_fixture_prefixes
#check @GeoLean.WaterCarbonPrefixAudit.exact_fixture_local_error
#check @GeoLean.WaterCarbonPrefixAudit.shared_fixture_error_uses_one_signed_amplitude

#print axioms GeoLean.Coupling.WaterCarbonPrefix.check_accepts
#print axioms GeoLean.Coupling.WaterCarbonPrefix.Checked.conserves_signed_prefix
#print axioms GeoLean.Coupling.WaterCarbonPrefix.Checked.receiver_prefix_error
#print axioms GeoLean.Coupling.WaterCarbonPrefix.receiver_prefix_affine
#print axioms GeoLean.Coupling.WaterCarbonPrefix.Checked.receiver_shared_prefix_error
#print axioms GeoLean.WaterCarbonPrefixFixture.original_support_accepted
#print axioms GeoLean.WaterCarbonPrefixFixture.signed_nominal_prefixes
#print axioms GeoLean.WaterCarbonPrefixFixture.shared_response_and_local_radius
#print axioms GeoLean.WaterCarbonPrefixFixture.translated_clock_is_distinct
#print axioms GeoLean.WaterCarbonPrefixFixture.same_widths_foreign_clock_refused
#print axioms GeoLean.WaterCarbonPrefixAudit.exact_fixture_prefixes
#print axioms GeoLean.WaterCarbonPrefixAudit.exact_fixture_local_error
#print axioms GeoLean.WaterCarbonPrefixAudit.shared_fixture_error_uses_one_signed_amplitude

end GeoLean.WaterCarbonPrefixAudit
