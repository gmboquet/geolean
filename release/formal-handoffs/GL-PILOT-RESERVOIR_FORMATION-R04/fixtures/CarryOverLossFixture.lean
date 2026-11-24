import GeoLean.ReservoirFormation.R04.CarryOverLoss

namespace GeoLean.ReservoirFormation.R04.CarryOverLossFixture

open GeoLean.Wire GeoLean.ReservoirFormation.R04.CarryOverLoss

def documents : Documents :=
  { request := ⟨"sha256:ab98318b7b605ded77ac45fabbd0fa8b4e44c2a9e53e24cce909db4d54b9e139", (include_str "request.json").toUTF8.data.toList⟩
    thermalRequest := ⟨"sha256:8e69e2a44d8f82a32ddb44392e8183e963174fd32b4f17a0c1f241476b4b9c2f", (include_str "thermal-request.json").toUTF8.data.toList⟩
    law := ⟨"sha256:6346eb6eb2375962394b4174f5e3eed5c264fe63e8a6487e919a66c0aa6cf3b8", (include_str "law.json").toUTF8.data.toList⟩
    report := ⟨"sha256:18d4c3ca1828a5c9790c82cafe285cec1b62ca9eaeda153acd0d211009c29df4", (include_str "result.json").toUTF8.data.toList⟩ }

def selection (material : Documents) : Selected :=
  { pins := material.pins
    formation := "artificial-source"
    trap := "artificial-trap"
    datedHistory := "synthetic-dated"
    thermalHistory := "synthetic-thermal"
    olderEvent := "opening"
    firstCheckpoint := "first-checkpoint" }

def limits : Limits := {bytes := 16384, depth := 14, nodes := 2048, stringChars := 256}

inductive Outcome where
  | accepted (retained escaped captured spilled : Band)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (material : Documents) : Outcome :=
  match check (selection material) material limits with
  | .ok checked =>
    let flow := checked.parsed.reported
    .accepted flow.retained flow.escaped flow.captured flow.spilled
  | .error why => .rejected why

#guard observe documents = .accepted (5, 5) (4, 5) (1, 3/2) (0, 3/2)
#eval observe documents

end GeoLean.ReservoirFormation.R04.CarryOverLossFixture
