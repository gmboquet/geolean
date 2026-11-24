import GeoLean.ReservoirFormation.R01.ThermalRate

namespace GeoLean.ReservoirFormation.R01.ThermalRateFixture

open GeoLean.Wire GeoLean.ReservoirFormation.R01.ThermalRate

def documents : Documents :=
  { request := ⟨"sha256:9b864ffd7fe32fb153fb7bf2b6e90c4453bb02984ae2d189b5471caaaf031157", (include_str "request.json").toUTF8.data.toList⟩
    model := ⟨"sha256:50802117eb7e576a704bb2276de550a253a8398d064ff99249916c9d913f7a69", (include_str "model.json").toUTF8.data.toList⟩
    report := ⟨"sha256:fb1ff08ca1b1ee2da8529615510d68f7200c5c8e4f7f60899499e9745ec27dff", (include_str "result.json").toUTF8.data.toList⟩ }

def selection (material : Documents) : Selected :=
  { pins := material.pins
    chronology := "sha256:0fd15cf5c02a43042b1a6a1595edf2944d178e62d6c72ee9da667063f289f2e0"
    formation := "artificial-formation"
    datedHistory := "dated-synthetic"
    thermalHistory := "thermal-synthetic"
    olderEvent := "burial-start"
    youngerEvent := "burial-end"
    stageIndex := 0 }

def limits : Limits := {bytes := 16384, depth := 12, nodes := 2048, stringChars := 256}

inductive Outcome where
  | accepted (temperature : Rat) (rate : Rat × Rat)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (material : Documents) : Outcome :=
  match check (selection material) material limits with
  | .ok checked => .accepted checked.parsed.reportedTemperature checked.parsed.reportedRate
  | .error why => .rejected why

#guard observe documents = .accepted 350
  (3807254656647399603509906376902738731170839988217701531349 / 15692754338466701909589473558019166040255888611160086282240, 761450931329479920701981275380547746234167997649824553283 / 3138550867693340381917894711603833208051177722232017256448)
#eval observe documents

end GeoLean.ReservoirFormation.R01.ThermalRateFixture
