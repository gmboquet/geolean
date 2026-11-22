import GeoLean.General.TemporalTargetSource

namespace GeoLean.TemporalTargetSourceFixture
open GeoLean.General.TemporalTargetSource GeoLean.Wire

private def pin := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

private def axisText (id direction epoch : String) : String :=
  r#"{"canonical_meaning":"years-CE/v1","convention_id":""# ++ id ++
    r#"","direction":""# ++ direction ++ r#"","epoch_offset":""# ++ epoch ++
    r#"","source_digest":""# ++ pin ++ r#"","unit":"year"}"#

private def targetText (axis kind lower upper : String) : String :=
  r#"{"axis":"# ++ axis ++ r#","dimension":[0,0,1,0,0,0,0],"id":"event-age","kind":""# ++ kind ++
    r#"","operator":null,"scale":"1/1","support":{"lower":""# ++ lower ++ r#"","upper":""# ++ upper ++ r#""}}"#

private def valueText (epoch upper kind : String) : String :=
  let ce := axisText "ce" "forward" "0/1"
  r#"{"converted":"# ++ targetText ce kind "1850/1" upper ++ r#","destination":"# ++ ce ++
    r#","format":"scicert-temporal-target-conversion/0.1","target":"# ++
    targetText (axisText "bp-1950" "reverse" epoch) "nominal-age" "50/1" "100/1" ++ "}"

private def limits : Limits := {bytes := 2048, depth := 16, nodes := 128}

private def fromText (original : String) : Option Packet :=
  decodeBytes decodeValidPacket original.toUTF8.data.toList limits

private def bp : Axis := ⟨"bp-1950", .year, .reverse, 1950, pin⟩
private def ce : Axis := ⟨"ce", .year, .forward, 0, pin⟩
private def source : Target := ⟨"event-age", .nominalAge, timeDimension, 1, some bp, ⟨50, 100⟩, none⟩
private def destination : Target :=
  ⟨"event-age", .nominalAge, timeDimension, 1, some ce, ⟨1850, 1900⟩, none⟩

private def original := valueText "1950/1" "1900/1" "nominal-age"

theorem accepted_original_temporal_support :
    source.realSupport = destination.realSupport ∧ source.realSupport = Set.Icc 1850 1900 := by
  have accepted : fromText original = some ⟨source, ce, destination⟩ := by decide +kernel
  have same := (decodeBytes_realSupport_exact (bytes := original.toUTF8.data.toList)
    (limits := limits) (packet := ⟨source, ce, destination⟩) accepted).1
  change source.realSupport = destination.realSupport at same
  refine ⟨same, ?_⟩
  rw [same, Target.realSupport_canonical destination (by decide +kernel)]
  norm_num [destination, Target.canonicalSupport, Interval.realSupport, ordered,
    Axis.toCanonical, Axis.sign, Axis.scale, ce]

theorem changed_original_epoch_refused :
    (fromText (valueText "1951/1" "1900/1" "nominal-age")).isNone = true := by
  decide +kernel

theorem changed_converted_endpoint_refused :
    (fromText (valueText "1950/1" "1901/1" "nominal-age")).isNone = true := by
  decide +kernel

theorem changed_converted_kind_refused :
    (fromText (valueText "1950/1" "1900/1" "physical-time")).isNone = true := by
  decide +kernel

#print axioms accepted_original_temporal_support
#print axioms changed_original_epoch_refused
#print axioms changed_converted_endpoint_refused
#print axioms changed_converted_kind_refused

end GeoLean.TemporalTargetSourceFixture
