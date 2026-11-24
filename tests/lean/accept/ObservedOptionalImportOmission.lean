import GeoLean.Foundation.OptionalImportPolicy
import Mathlib.Tactic.Eval

namespace GeoLean.ObservedOptionalImportOmissionFixture

open GeoLean.Foundation.OptionalImportPolicy
open GeoLean.Wire (Limits)

set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

private def limits : Limits := {bytes := 1024}

private def measured : Environment :=
  ⟨⟨"sha256:9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437", 49968, "application/octet-stream"⟩,
    ⟨"sha256:b707cf8f76188d2e6e541483e962d4c0c6c4e1b69129a79f371674d44ff86233", 65996, "text/plain"⟩,
    (eval% (include_str "../../fixtures/optional_import_policy/mandatory-package-names.txt").splitOn "\n"),
    (eval% (include_str "../../fixtures/optional_import_policy/measured-import-names.txt").splitOn "\n")⟩

private def physlibOriginal : List UInt8 :=
  (include_str "../../fixtures/optional_import_policy/physlib-omission.json").toUTF8.data.toList

private def sciLeanOriginal : List UInt8 :=
  (include_str "../../fixtures/optional_import_policy/scilean-omission.json").toUTF8.data.toList

theorem original_physlib_omitted :
    (checkOmission measured physlibOriginal limits).map CheckedOmission.library = some .physlib := by
  decide +kernel

theorem original_scilean_omitted :
    (checkOmission measured sciLeanOriginal limits).map CheckedOmission.library = some .sciLean := by
  decide +kernel

theorem omission_does_not_supply_reuse_review (observed : ModuleIdentity) :
    checkReuse measured .physlib observed none = false ∧ checkReuse measured .sciLean observed none = false :=
  ⟨rfl, rfl⟩

#print axioms original_physlib_omitted
#print axioms original_scilean_omitted
#print axioms omission_does_not_supply_reuse_review

end GeoLean.ObservedOptionalImportOmissionFixture
