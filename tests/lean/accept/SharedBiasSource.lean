import GeoLean.Validation.SharedBiasSource

namespace GeoLean.SharedBiasSourceFixture

open GeoLean.General (SourceIndex)
open GeoLean.Wire (Limits)
open GeoLean.Validation
open SharedBiasWorld (Outcome)
open SharedBiasOriginals (Document ReadingOriginals)
open SharedBiasSource (WorldRegistration Originals Pins)

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def group : Document :=
  ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/group.json"), ⟨"sha256:9ce7c3c008fcfee49702b667e1666953a63e7a5018655f0ae598f1f9136ac845", 113⟩⟩

private def unit : Document :=
  ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/unit.json"), ⟨"sha256:0ac32c30547e7fcff76523fb509f53d8a7d92de8564f7142b7b19ff2494dc78d", 92⟩⟩

private def calibration : Document :=
  ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/calibration.json"), ⟨"sha256:00f8c4495dfcb7381456bb62726d8bf850478d72f311fc5de367a7e156bf9922", 292⟩⟩

private def conflictWorld : Document :=
  ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/conflict/world.json"), ⟨"sha256:a6c901b9411083e209d7560e25d3c489c0e3fc19f509618da6fa782c81436d64", 89⟩⟩

private def conflictRegistration : WorldRegistration :=
  ⟨⟨⟨conflictWorld.measured, group.measured, unit.measured⟩,
    calibration.measured,
    [⟨⟨"sha256:e22d4ecdc7b54d7ebec5a30711ad2f9ea2adee2fb3e99605f2931caab998a611", 382⟩, ⟨"sha256:4c421ab52d355b0507028df3893b51c2794bcb375820586b4ae302f8d35a659e", 669⟩⟩,
      ⟨⟨"sha256:e22d4ecdc7b54d7ebec5a30711ad2f9ea2adee2fb3e99605f2931caab998a611", 382⟩, ⟨"sha256:4e64dcf7a31377090df43a78d0d64dfe373c242b76eed3718855d3e8425c7135", 668⟩⟩,
      ⟨⟨"sha256:e22d4ecdc7b54d7ebec5a30711ad2f9ea2adee2fb3e99605f2931caab998a611", 382⟩, ⟨"sha256:a56bf26cbb1af0d4589b0eed2aaf76cae84be1bb152c52fd678dd2d7a6f72462", 668⟩⟩]⟩, (-3, 3)⟩

private def conflictReading1 : ReadingOriginals :=
  ⟨⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/conflict/lower-reading-prediction.json"), ⟨"sha256:e22d4ecdc7b54d7ebec5a30711ad2f9ea2adee2fb3e99605f2931caab998a611", 382⟩⟩,
   ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/conflict/lower-reading-observation.json"), ⟨"sha256:4c421ab52d355b0507028df3893b51c2794bcb375820586b4ae302f8d35a659e", 669⟩⟩⟩

private def conflictReading2 : ReadingOriginals :=
  ⟨⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/conflict/upper-reading-prediction.json"), ⟨"sha256:e22d4ecdc7b54d7ebec5a30711ad2f9ea2adee2fb3e99605f2931caab998a611", 382⟩⟩,
   ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/conflict/upper-reading-observation.json"), ⟨"sha256:4e64dcf7a31377090df43a78d0d64dfe373c242b76eed3718855d3e8425c7135", 668⟩⟩⟩

private def conflictOriginals : SharedBiasWorldSource.Originals :=
  ⟨conflictWorld, group, unit, calibration, [some conflictReading1, some conflictReading2, none]⟩

private def touchingWorld : Document :=
  ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/touching/world.json"), ⟨"sha256:509709b4bcbe1d282ea08c24f256353dd58da889d298125331167d613e4ba3f8", 89⟩⟩

private def touchingRegistration : WorldRegistration :=
  ⟨⟨⟨touchingWorld.measured, group.measured, unit.measured⟩,
    calibration.measured,
    [⟨⟨"sha256:a6a3fe2d08c42b78e1928ed5f9be25773dbf080de7a1c48959173e4cd9c2efec", 382⟩, ⟨"sha256:3eb77bba360c4285506eec6059fe211c2f39e1e23dcdb9e41528eca4e516e321", 669⟩⟩,
      ⟨⟨"sha256:a6a3fe2d08c42b78e1928ed5f9be25773dbf080de7a1c48959173e4cd9c2efec", 382⟩, ⟨"sha256:76952183cef48bc5436826f588efcb4d291b64217287f1d9159e368ffcb05261", 669⟩⟩]⟩, (-3, 3)⟩

private def touchingReading1 : ReadingOriginals :=
  ⟨⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/touching/lower-reading-prediction.json"), ⟨"sha256:a6a3fe2d08c42b78e1928ed5f9be25773dbf080de7a1c48959173e4cd9c2efec", 382⟩⟩,
   ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/touching/lower-reading-observation.json"), ⟨"sha256:3eb77bba360c4285506eec6059fe211c2f39e1e23dcdb9e41528eca4e516e321", 669⟩⟩⟩

private def touchingReading2 : ReadingOriginals :=
  ⟨⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/touching/upper-reading-prediction.json"), ⟨"sha256:a6a3fe2d08c42b78e1928ed5f9be25773dbf080de7a1c48959173e4cd9c2efec", 382⟩⟩,
   ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/touching/upper-reading-observation.json"), ⟨"sha256:76952183cef48bc5436826f588efcb4d291b64217287f1d9159e368ffcb05261", 669⟩⟩⟩

private def touchingOriginals : SharedBiasWorldSource.Originals :=
  ⟨touchingWorld, group, unit, calibration, [some touchingReading1, some touchingReading2]⟩

private def unavailableWorld : Document :=
  ⟨raw (include_str "../../fixtures/shared_systematic_consistency/original/unavailable/world.json"), ⟨"sha256:f895a397c259fc41e445b88e61396bd58776e2bd6c9387e1662c3cbb492964c6", 92⟩⟩

private def unavailableRegistration : WorldRegistration :=
  ⟨⟨⟨unavailableWorld.measured, group.measured, unit.measured⟩,
    calibration.measured,
    [⟨⟨"sha256:4d1959e5a42f10c70b3ec548bb940ff7f463755f256ae4293a7fe649fda879c7", 382⟩, ⟨"sha256:5fd6fb2d4a6d800dd7578cfdd0510a600c3129f6a7fccd10ef1429a702402263", 669⟩⟩]⟩, (-3, 3)⟩

private def contradictionInput : Originals :=
  ⟨⟨raw (include_str "../../fixtures/shared_systematic_consistency/contradiction/request.json"), ⟨"sha256:54a3da57f33b28c2998cacba359f7a719cdb36a22a299c3317572b6482dc3f8b", 2860⟩⟩,
   ⟨raw (include_str "../../fixtures/shared_systematic_consistency/contradiction/report.json"), ⟨"sha256:71b90bd9e85750fbdc2a5a3c7a818ee3ca8619b3feb971085ca07d3dfaa2189d", 1391⟩⟩,
   [some conflictOriginals, some touchingOriginals, none]⟩

private def contradictionSelection : SharedBiasSource.Request :=
  ⟨[conflictRegistration, touchingRegistration, unavailableRegistration]⟩

private def compatibleInput : Originals :=
  ⟨⟨raw (include_str "../../fixtures/shared_systematic_consistency/compatible/request.json"), ⟨"sha256:c8fdfef3704b0f350c45ce2e9ebbea67b80baa660bd2ce54401a0d74e7477ee1", 996⟩⟩,
   ⟨raw (include_str "../../fixtures/shared_systematic_consistency/compatible/report.json"), ⟨"sha256:9e306888493f0d5eed739602742bd260913ee4e858275540daf7b00d8bfbb458", 640⟩⟩,
   [some touchingOriginals]⟩

private def compatibleSelection : SharedBiasSource.Request :=
  ⟨[touchingRegistration]⟩

private def unresolvedInput : Originals :=
  ⟨⟨raw (include_str "../../fixtures/shared_systematic_consistency/open/request.json"), ⟨"sha256:85d98d9745617c1b7ad0d7c6cfc1b284c894f63dcf2d428fbf00fa119e7eec0e", 1705⟩⟩,
   ⟨raw (include_str "../../fixtures/shared_systematic_consistency/open/report.json"), ⟨"sha256:664c3675becfd052f68beb426dc346edd383906e356ec9606a8bad1f5bc167a2", 869⟩⟩,
   [some touchingOriginals, none]⟩

private def unresolvedSelection : SharedBiasSource.Request :=
  ⟨[touchingRegistration, unavailableRegistration]⟩

private def pins (input : Originals) : Pins := ⟨input.request.measured, input.report.measured⟩

private def accepts (input : Originals) (selected : SharedBiasSource.Request) (expected : Outcome)
    (outcomes : List Outcome) : Bool :=
  match SharedBiasSource.replay input (pins input) selected limits 256 with
  | .error _ => false
  | .ok checked =>
    decide (checked.report.val.decision = expected ∧ checked.report.val.worlds.map SharedBiasSource.Result.outcome = outcomes)

#guard accepts contradictionInput contradictionSelection .contradictory [.contradictory, .conditionalCompatible, .openOutcome]
#guard accepts compatibleInput compatibleSelection .conditionalCompatible [.conditionalCompatible]
#guard accepts unresolvedInput unresolvedSelection .openOutcome [.conditionalCompatible, .openOutcome]

private def exactProjection : Bool :=
  match SharedBiasSource.replay contradictionInput (pins contradictionInput) contradictionSelection limits 256 with
  | .error _ => false
  | .ok checked =>
    match checked.report.val.worlds with
    | [conflict, compatible, unresolved] =>
      decide (conflict.bounds.map SharedBiasSource.Bounds.band = some ((1, 0) : ℚ × ℚ) ∧
        conflict.bounds.map SharedBiasSource.Bounds.lowerSource = some conflictReading1.observation.measured ∧
        conflict.bounds.map SharedBiasSource.Bounds.upperSource = some conflictReading2.observation.measured ∧
        conflict.missing.length = 1 ∧ compatible.bounds.map SharedBiasSource.Bounds.band = some ((1, 1) : ℚ × ℚ) ∧
        unresolved.bounds = none ∧ unresolved.missing.length = 1)
    | _ => false

#guard exactProjection

open SharedSystematicConsistency

/-- The two measured touching windows admit exactly one shared error. -/
theorem touching_readings_force_exact_bias {bias : ℝ}
    (left : Reading.Supports ⟨10, (11, 12), (0, 0)⟩ bias)
    (right : Reading.Supports ⟨10, (10, 11), (0, 0)⟩ bias) : bias = 1 := by
  let a : Reading := ⟨10, (11, 12), (0, 0)⟩
  let b : Reading := ⟨10, (10, 11), (0, 0)⟩
  have ha := (Reading.permitted_iff (reading := a) (by decide +kernel) bias).mpr left
  have hb := (Reading.permitted_iff (reading := b) (by decide +kernel) bias).mpr right
  have lo := ha.1
  have hi := hb.2
  norm_num [a, b, Reading.permitted] at lo hi
  linarith

#print axioms touching_readings_force_exact_bias

end GeoLean.SharedBiasSourceFixture
