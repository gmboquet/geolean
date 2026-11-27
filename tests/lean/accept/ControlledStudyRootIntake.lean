import GeoLean.Proof.ControlledStudyRootIntake

namespace GeoLean.ControlledStudyRootIntakeFixture

open GeoLean.Wire GeoLean.Wire.Graph
open GeoLean.Proof.ControlledStudyRootIntake (deriveInventory)

private def ref (letter : Char) : Ref :=
  ⟨"sha256:" ++ String.mk (List.replicate 64 letter), "certificate", "0.2"⟩

private def node (reference : Ref) (children : List Ref) : Entry :=
  ⟨reference.digest, ⟨reference.kind, reference.version,
    .object [("dependencies", .array (children.map refValue))]⟩⟩

private def first := ref 'a'
private def second := ref 'b'
private def intermediate := ref 'c'
private def shared := ref 'd'
private def outside := ref 'e'

private def graph : Packet :=
  ⟨[node first [intermediate], node second [shared], node intermediate [shared], node shared []],
    [first, second], []⟩

#eval show IO Unit from do
  let derived := deriveInventory graph
  unless checkInventory graph derived do
    throw (IO.userError "derived inventory for the original root union failed")
  unless lookupInventory derived.paths shared.digest == some (1, [shared.digest]) do
    throw (IO.userError "shared entry lost the shortest path from the second root")
  let unreachable := { graph with objects := node outside [] :: graph.objects }
  if checkInventory unreachable (deriveInventory unreachable) then
    throw (IO.userError "generated inventory accepted an unused object")
  let duplicate := { graph with objects := node first [intermediate] :: graph.objects }
  if checkInventory duplicate (deriveInventory duplicate) then
    throw (IO.userError "generated inventory accepted a duplicate object")
  IO.println "W48 inventory root union checked; unused and duplicate objects refused"

end GeoLean.ControlledStudyRootIntakeFixture
