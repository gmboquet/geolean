import GeoLean.ReservoirFormation.R04.CarryOverLossFixture

open GeoLean.ReservoirFormation.R04.CarryOverLoss GeoLean.ReservoirFormation.R04.CarryOverLossFixture

def misallocatedEscapeReport : Original :=
  ⟨"sha256:8a42c88b73774340b938a54a717e07b2f0615eb6eda99bbe3d5efceba1346d5a", (include_str "result-new-stock-escape.json").toUTF8.data.toList⟩

def misallocatedEscapeDocuments : Documents := { documents with report := misallocatedEscapeReport }

#guard observe misallocatedEscapeDocuments = .rejected .flowMismatch
#eval observe misallocatedEscapeDocuments
