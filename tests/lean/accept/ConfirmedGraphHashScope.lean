import GeoLean.Proof.ConfirmedGraphHashScope

namespace GeoLean.ConfirmedGraphHashScopeFixture

open GeoLean.Wire GeoLean.Wire.Graph

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def bytes (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536, depth := 24, nodes := 4096}
private def space : Ref :=
  ⟨"sha256:ddf491f9216eaaed8bc746c667cca322a0bd2f0a79358c393060c181dc00759f", "space", "0.2"⟩
private def vector : Ref :=
  ⟨"sha256:5e01cb9c4f816ef28d70289dc705f57f1facd7cf7cab1aeaf4bf7e540f5ad6ad", "vector", "0.2"⟩
private def inventory : InventoryWitness := ⟨[(space.digest, 0, []), (vector.digest, 1, [])]⟩

private def original := bytes (include_str "../../fixtures/graph_confirmation/full-inventory.json")
private def spacePreimage := Canonical.hashPreimage (bytes (include_str "../../fixtures/graph_confirmation/space-object.json"))
private def vectorPreimage := Canonical.hashPreimage (bytes (include_str "../../fixtures/graph_confirmation/vector-object.json"))

private def digestFor (fallback : String) (input : List UInt8) : String :=
  if input = spacePreimage then space.digest
  else if input = vectorPreimage then vector.digest
  else fallback

private def compareViews : Bool :=
  match confirmPacketRoot (digestFor "") original limits ⟨0, space⟩ inventory 16,
        confirmPacketRoot (digestFor "outside selected originals") original limits ⟨0, space⟩ inventory 16 with
  | .ok first, .ok second => decide (first.view = second.view ∧ first.view.order = [space] ∧
      first.view.requests.map HashRequest.declaredDigest = [space.digest] ∧ first.view.packet.objects.length = 2)
  | _, _ => false

theorem agreeing_hash_functions_preserve_view : compareViews = true := by decide +kernel

#print axioms agreeing_hash_functions_preserve_view

private def changedDigest (input : List UInt8) : String :=
  if input = vectorPreimage then space.digest else digestFor "" input

private def refusesUnselectedChange : Bool :=
  match checkOrderedPacketRoot original limits ⟨0, space⟩ inventory 16,
        confirmPacketRoot changedDigest original limits ⟨0, space⟩ inventory 16 with
  | .ok view, .error .hashMismatch => decide (view.order = [space] ∧
      view.requests.map HashRequest.declaredDigest = [space.digest] ∧
      changedDigest spacePreimage = space.digest ∧ changedDigest vectorPreimage ≠ vector.digest)
  | _, _ => false

theorem changed_unselected_digest_refuses_confirmation : refusesUnselectedChange = true := by decide +kernel

#print axioms changed_unselected_digest_refuses_confirmation

end GeoLean.ConfirmedGraphHashScopeFixture
