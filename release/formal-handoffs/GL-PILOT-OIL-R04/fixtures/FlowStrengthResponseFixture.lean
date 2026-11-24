import GeoLean.Oil.R04.FlowStrengthResponse

namespace GeoLean.Oil.R04.FlowStrengthResponseFixture

open GeoLean.Wire GeoLean.Oil.R04.FlowStrengthResponse
open GeoLean.Coupling.ReactionConstitutiveBalance (Band)

def request : Original := ⟨"sha256:e09be725b7e434a883aba75e7107c8a74326a8518df387d2858cc31c4add1ba8", (include_str "request.json").toUTF8.data.toList⟩
def protocol : Original := ⟨"sha256:eb1776d021d4c0c46eae7ad7ad99303db3795adbff0e051d9b47ae5453eb3317", (include_str "protocol.json").toUTF8.data.toList⟩
def chart : Original := ⟨"sha256:0bea2225c1a6d0c3c6f5e290a54c028bd94e1107a5fa0ea0ced92f73d7a23af0", (include_str "chart.json").toUTF8.data.toList⟩
def law : Original := ⟨"sha256:f957f4bbfc064388d1953fff70d9be6a2507545721c360c7f7c69e193a7268a7", (include_str "law.json").toUTF8.data.toList⟩
def report : Original := ⟨"sha256:c5a8317f47038a3a6831be5778fd7caddfb493d0594673d9d806a4b1550e6c59", (include_str "report.json").toUTF8.data.toList⟩

def documents : Documents := ⟨request, protocol, chart, law, report⟩

def targetSelection (material : Documents) : Selected := ⟨material.pins, "test-reservoir-material"⟩

def limits : Limits := {bytes := 32768, depth := 20, nodes := 8192, stringChars := 1024}

inductive Outcome where
  | accepted (before after response : Rat × Rat) (dir : Direction) (sourceStatus : String)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def pair (band : Band) : Rat × Rat := (band.lower, band.upper)

def observe (selection : Selected) (material : Documents) : Outcome :=
  match check selection material limits with
  | .ok valid =>
    let r := valid.parsed.report
    .accepted (pair r.baselineStrength) (pair r.flowStrength) (pair r.response) r.decision valid.parsed.sourceStatus
  | .error failure => .rejected failure

#guard observe (targetSelection documents) documents = .accepted (108, 112) (96, 100) (-16, -8) .decrease "OPEN"
#eval observe (targetSelection documents) documents

end GeoLean.Oil.R04.FlowStrengthResponseFixture
