import GeoLean.ReservoirFormation.R01.ThermalRateFixture

open GeoLean.ReservoirFormation.R01.ThermalRate GeoLean.ReservoirFormation.R01.ThermalRateFixture

def narrowedRateReport : Original :=
  ⟨"sha256:2f67bed32199719dcaa9d0153adee3c97649c09fb94f9606f56091b5dce4c25b", (include_str "result-inward-rate.json").toUTF8.data.toList⟩

def narrowedRateDocuments : Documents := { documents with report := narrowedRateReport }

#guard observe narrowedRateDocuments = .rejected .rateEnclosureMismatch
#eval observe narrowedRateDocuments
