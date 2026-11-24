import GeoLean.Carbon.R04.GeologicalStockCellFixture

namespace GeoLean.Carbon.R04.GeologicalStockCellNegativeFixture

open GeoLean.Carbon.R04.GeologicalStockCell
open GeoLean.Carbon.R04.GeologicalStockCellFixture

def changed : Original := ⟨"sha256:8e237ecd753a28dc22a8c4b38edb0b8ca701563d761b8779accc48d17cc8a20a",
  (include_str "receiver-wrong-stock-vertex.json").toUTF8.data.toList⟩

def variant : Documents := { documents with receiver := changed }

#guard observe (targetSelection variant) variant = .rejected .vertexMismatch
#eval observe (targetSelection variant) variant

end GeoLean.Carbon.R04.GeologicalStockCellNegativeFixture
