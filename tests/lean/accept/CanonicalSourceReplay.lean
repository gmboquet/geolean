import GeoLean.Wire.CanonicalSource
import GeoLean.Wire.Graph.EnvelopeCodec

namespace GeoLean.CanonicalSourceFixture

open GeoLean.Wire GeoLean.Wire.Canonical

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def bytes (text : String) := text.toUTF8.data.toList
private def exactGolden (source canonical : String) : Bool :=
  match checkSource (bytes source) with
  | .error _ => false
  | .ok checked =>
    let expected := bytes canonical
    checked.canonical == expected &&
      checked.preimage .sciCertCoreV02 == bytes "scicert-core/0.2" ++ [0] ++ expected &&
      checked.preimage .geoLeanCoreV02 == bytes "geolean-core/0.2" ++ [0] ++ expected

theorem retained_empty : exactGolden " { \t } \n" "{}" = true := by decide +kernel

theorem retained_order_and_integer_bounds :
    exactGolden r#"{"z":"\u0041","A":[true,false,null,9223372036854775807,-9223372036854775808]}"#
      r#"{"A":[true,false,null,9223372036854775807,-9223372036854775808],"z":"A"}"# = true := by decide +kernel

theorem retained_canonical_escapes :
    exactGolden r#"{"slash":"\u005c","q":"\u0022","r":"3/2"}"#
      r#"{"q":"\"","r":"3/2","slash":"\\"}"# = true := by decide +kernel

private def originalObject : Value := .object [("z", .integer 1), ("A", .bool true)]
private def canonicalObject : Value := .object [("A", .bool true), ("z", .integer 1)]
private def ingressLimits : Limits := {bytes := 32, depth := 4, nodes := 12}

private def reopenedObject : Option (Bool × List UInt8 × List UInt8 × List UInt8) := do
  let emitted ← (canonicalEncodeFast originalObject ingressLimits).toOption
  let reopened ← (checkSource emitted ingressLimits).toOption
  return (valueEq reopened.value canonicalObject, reopened.canonical,
    reopened.preimage .sciCertCoreV02, reopened.preimage .geoLeanCoreV02)

theorem well_keyed_object_reopens_under_the_same_limits :
    reopenedObject = some (true, bytes r#"{"A":true,"z":1}"#,
      bytes "scicert-core/0.2" ++ [0] ++ bytes r#"{"A":true,"z":1}"#,
      bytes "geolean-core/0.2" ++ [0] ++ bytes r#"{"A":true,"z":1}"#) := by
  decide +kernel

private def failure (input : List UInt8) (limits : Limits := {}) : Option Error :=
  match checkSource input limits with
  | .error error => some error
  | .ok _ => none

theorem tightened_byte_limit_refuses_both_original_paths :
    canonicalEncodeFast originalObject {ingressLimits with bytes := 15} = .error (.decoding .byteLimit) ∧
      failure (bytes r#"{"A":true,"z":1}"#) {ingressLimits with bytes := 15} = some .byteLimit := by
  exact ⟨rfl, rfl⟩

theorem tightened_node_limit_refuses_both_original_paths :
    canonicalEncodeFast originalObject {ingressLimits with nodes := 2} = .error (.decoding .nodeLimit) ∧
      failure (bytes r#"{"A":true,"z":1}"#) {ingressLimits with nodes := 2} = some .nodeLimit := by
  exact ⟨rfl, rfl⟩

theorem duplicate_key_refused : failure (bytes r#"{"x":1,"x":2}"#) = some .duplicateKey := by rfl
theorem negative_zero_refused : failure (bytes "-0") = some .noncanonicalInteger := by rfl
theorem invalid_utf8_refused : failure [255] = some .nonAscii := by rfl
theorem bom_refused : failure ([239,187,191] ++ bytes "{}") = some .bom := by rfl
theorem surrogate_refused : failure (bytes r#""\ud800""#) = some .nonAscii := by rfl
theorem excessive_depth_refused : failure (List.replicate 129 91 ++ [48] ++ List.replicate 129 93) = some .depthLimit :=
  by decide +kernel
theorem float_refused : failure (bytes "1.0") = some .floatToken := by rfl
theorem integer_overflow_refused : failure (bytes "9223372036854775808") = some .integerLimit := by rfl
theorem non_ascii_refused : failure (bytes r#""\u03b8""#) = some .nonAscii := by rfl

theorem bundle_shape_refused_in_both_forms :
    Graph.decodePacketBytes (bytes "[]") = .error .shape ∧
      Graph.decodePacket (normalizeFast (.array [])) = none := ⟨rfl, rfl⟩

theorem empty_nested_container_refused_in_both_forms :
    failure (bytes "[[]]") {depth := 1} = some .depthLimit ∧
      canonicalEncodeFast (.array [.array []]) {depth := 1} = .error (.decoding .depthLimit) := ⟨rfl, rfl⟩

private def retainedBundle : String := include_str "../../fixtures/canonical_source/bundle.json"
private def expectedRoot : Graph.Ref :=
  ⟨"sha256:00cfe6f3cd7577381eb1db4a56440e9686bbe7f1683ab6fd92b27d9d11cb455d", "space", "0.2"⟩

private def bundleRoots : Option (List Graph.Ref) :=
  ((Graph.decodePacketBytes (bytes retainedBundle)).toOption).map Graph.Packet.roots

theorem retained_bundle_root : bundleRoots = some [expectedRoot] := by decide +kernel

#print axioms retained_empty
#print axioms retained_order_and_integer_bounds
#print axioms retained_canonical_escapes
#print axioms well_keyed_object_reopens_under_the_same_limits
#print axioms tightened_byte_limit_refuses_both_original_paths
#print axioms tightened_node_limit_refuses_both_original_paths
#print axioms duplicate_key_refused
#print axioms negative_zero_refused
#print axioms invalid_utf8_refused
#print axioms bom_refused
#print axioms surrogate_refused
#print axioms excessive_depth_refused
#print axioms float_refused
#print axioms integer_overflow_refused
#print axioms non_ascii_refused
#print axioms bundle_shape_refused_in_both_forms
#print axioms empty_nested_container_refused_in_both_forms
#print axioms retained_bundle_root

end GeoLean.CanonicalSourceFixture
