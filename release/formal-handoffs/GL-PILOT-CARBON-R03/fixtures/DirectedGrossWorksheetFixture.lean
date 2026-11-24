import GeoLean.Carbon.R03.DirectedGrossWorksheet

namespace GeoLean.Carbon.R03.DirectedGrossWorksheetFixture

open GeoLean.Wire GeoLean.Carbon.R03.DirectedGrossWorksheet
open GeoLean.Validation.SharedSystematicConsistency (Band)

def originalTarget : Original := ⟨"sha256:027bca95604a3087bb247f6bb69ab26ee62034e00d6e30aea30bd8209f731d5a", (include_str "target.json").toUTF8.data.toList⟩
def originalConfiguration : Original := ⟨"sha256:b4a6f5d30a69ca6c2801af3fcf0c900b7a999c48370e29ee91ccfd7684af49a3", (include_str "configuration.json").toUTF8.data.toList⟩
def originalProcedure : Original := ⟨"sha256:b30d9225f8f34202c59d2da577b612530684a20de3b693eb6ba72bec608609c2", (include_str "procedure.json").toUTF8.data.toList⟩
def originalCalibration : Original := ⟨"sha256:54c6ce24b25bad7222b4eb9e8f5410c6edd01cf167463ddbf4c86d20f4862b2e", (include_str "calibration.json").toUTF8.data.toList⟩
def originalWorksheet : Original := ⟨"sha256:2bbcea1172ebf3281f64b854c7d3039dfd48003fb247e35b28e0e36e9c444b19", (include_str "worksheet.json").toUTF8.data.toList⟩
def originalMeasurement : Original := ⟨"sha256:52ef2eee23ef7a20d60ca93ea6f1f4083c4eeef8906f9499310ddd5d99057f2e", (include_str "measurement.json").toUTF8.data.toList⟩

def documents : Documents :=
  ⟨originalTarget, originalConfiguration, originalProcedure, originalCalibration, originalWorksheet, originalMeasurement⟩

def targetSelection (material : Documents) : Selected :=
  ⟨material.pins, "respiratory-export", "sha256:8bd02cf51e5d02f260d72b51aef7bd60a005a52e1dc367cb17c29882c87414c8"⟩

def limits : Limits := {bytes := 16384, depth := 20, nodes := 4096, stringChars := 1024}

inductive Outcome where
  | accepted (direction : Direction) (unsigned directed : Band)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (selection : Selected) (material : Documents) : Outcome :=
  match check selection material limits with
  | .ok valid => .accepted valid.row.direction valid.row.reported (valid.row.direction.orient valid.row.reported)
  | .error code => .rejected code

#guard observe (targetSelection documents) documents = .accepted .outgoing (9/4, 11/4) (-11/4, -9/4)
#eval observe (targetSelection documents) documents

end GeoLean.Carbon.R03.DirectedGrossWorksheetFixture
