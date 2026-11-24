import GeoLean.Foundation.OptionalImportPolicy
import Mathlib.Tactic.Eval

namespace GeoLean.MandatoryOptionalImportFixture

open GeoLean.Foundation.OptionalImportPolicy
open GeoLean.Wire (Limits)

set_option maxRecDepth 100000
set_option maxHeartbeats 150000000

private def limits : Limits := {bytes := 1024}

private def measured : Environment :=
  ⟨⟨"sha256:9544be237d91099efe1db8cb97d0c359fa13aa94f565e9972bfb8b63abbcb437", 49968, "application/octet-stream"⟩,
    ⟨"sha256:b707cf8f76188d2e6e541483e962d4c0c6c4e1b69129a79f371674d44ff86233", 65996, "text/plain"⟩,
    (eval% (include_str "../../fixtures/optional_import_policy/forced-mandatory-package-names.txt").splitOn "\n"),
    (eval% (include_str "../../fixtures/optional_import_policy/measured-import-names.txt").splitOn "\n")⟩

private def physlibOriginal : List UInt8 :=
  (include_str "../../fixtures/optional_import_policy/physlib-omission.json").toUTF8.data.toList

theorem original_omission_refuses_mandatory_physlib :
    (checkOmission measured physlibOriginal limits).isNone = true := by
  decide +kernel

#print axioms original_omission_refuses_mandatory_physlib

end GeoLean.MandatoryOptionalImportFixture
