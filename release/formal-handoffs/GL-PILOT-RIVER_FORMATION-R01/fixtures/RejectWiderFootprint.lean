import GeoLean.RiverFormation.R01.ClippedProfileAreaFixture

open GeoLean.RiverFormation.R01.ClippedProfileArea GeoLean.RiverFormation.R01.ClippedProfileAreaFixture

def widerAreaReport : Original :=
  ⟨"sha256:23188019b17556f344efe3ec18f7d16f1c3dbd1735d015e92dac274a9c4f4b6c", (include_str "result-wider-footprint.json").toUTF8.data.toList⟩

def widerAreaDocuments : Documents := { documents with report := widerAreaReport }

#guard observe widerAreaDocuments = .rejected .scoreMismatch
#eval observe widerAreaDocuments
