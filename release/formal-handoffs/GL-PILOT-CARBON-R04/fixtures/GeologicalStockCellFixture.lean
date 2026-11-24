import GeoLean.Carbon.R04.GeologicalStockCell

namespace GeoLean.Carbon.R04.GeologicalStockCellFixture

open GeoLean.Wire GeoLean.Carbon.R04.GeologicalStockCell

def request : Original := ⟨"sha256:ed5ec42e19b2283daed34c29c661bdc4ed42a2c51912b50cdb3852153d7dd4cf", (include_str "transfer-request.json").toUTF8.data.toList⟩
def materials : Original := ⟨"sha256:bc7d8cfa3c4979cd353e419fa9699317f2580147d68786a7485ef342505e81ec", (include_str "materials.json").toUTF8.data.toList⟩
def fitProjection : Original := ⟨"sha256:29a695b77a50960348561798772b25c0e82385338765d3e0d7f6f116f9e9dac2", (include_str "fit-projection.json").toUTF8.data.toList⟩
def receiver : Original := ⟨"sha256:14df1d63a4340001bd25e628308d246454eb83c6d1ae6688315c1df52ca475b1", (include_str "receiver.json").toUTF8.data.toList⟩

def documents : Documents := ⟨request, materials, fitProjection, receiver⟩

def targetSelection (material : Documents) : Selected :=
  ⟨material.pins, "test-geological-carbon", "test-history", 3⟩

def limits : Limits := {bytes := 16384, depth := 20, nodes := 4096, stringChars := 1024}

inductive Outcome where
  | accepted (stock : List Rat) (band : Option Band)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (selection : Selected) (material : Documents) : Outcome :=
  match check selection material limits with
  | .ok valid => .accepted (valid.cell.reported.map Vertex.stock) (reportedStockBand valid.cell.reported)
  | .error code => .rejected code

#guard observe (targetSelection documents) documents = .accepted [43, 31, 37] (some (31, 43))
#eval observe (targetSelection documents) documents

end GeoLean.Carbon.R04.GeologicalStockCellFixture
