import SharedBiasSource

namespace GeoLean.OriginalSharedBiasOpenNegative

open GeoLean.Validation
open SharedBiasOriginals (Document)
open private GeoLean.SharedBiasSourceFixture.unresolvedInput
  GeoLean.SharedBiasSourceFixture.unresolvedSelection GeoLean.SharedBiasSourceFixture.pins
  GeoLean.SharedBiasSourceFixture.limits from SharedBiasSource

private def falseDecision : Document :=
  ⟨(include_str "../../fixtures/shared_systematic_consistency/controls/forged-compatible-open/report.json").toUTF8.data.toList,
   ⟨"sha256:4fa5522cad8513232ba21a98b4d9209e5f871c5494de7f87bd46244d8f84e05a", 887⟩⟩

private def refusesCompatibleWhenOriginalWorldUnavailable : Bool :=
  let input := { GeoLean.SharedBiasSourceFixture.unresolvedInput with report := falseDecision }
  match SharedBiasSource.replay input (GeoLean.SharedBiasSourceFixture.pins input)
      GeoLean.SharedBiasSourceFixture.unresolvedSelection GeoLean.SharedBiasSourceFixture.limits 256 with
  | .ok _ => false
  | .error reason => decide (reason = .decisionMismatch)

#guard refusesCompatibleWhenOriginalWorldUnavailable

end GeoLean.OriginalSharedBiasOpenNegative
