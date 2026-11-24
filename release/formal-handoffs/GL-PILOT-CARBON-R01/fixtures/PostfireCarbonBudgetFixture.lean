import GeoLean.Carbon.R01.PostfireCarbonBudget

namespace GeoLean.Carbon.R01.PostfireCarbonBudgetFixture

open GeoLean.Wire GeoLean.Carbon.R01.PostfireCarbonBudget

def request : Original := ⟨"sha256:efed21219262883154c756478fbfe357d31f9d8e36cb698e9511a9774dca5223", (include_str "request.json").toUTF8.data.toList⟩
def protocol : Original := ⟨"sha256:be3ee8a65b9e4f0957e00a97f4bcb616db991ab9261d4364ae3cff03e1909943", (include_str "protocol.json").toUTF8.data.toList⟩
def run : Original := ⟨"sha256:70a60a3e7c89520c3ca9907a2bdd78dbea4754d88483069af8b4b50108180052", (include_str "run.json").toUTF8.data.toList⟩
def registration : Original := ⟨"sha256:295006cebf7bfe8546e00858fe53d2a28172581991a4bf8b35e40edfde647f11", (include_str "registration.json").toUTF8.data.toList⟩
def receiver : Original := ⟨"sha256:215751260f47137b8168e6758bc8ee7bf715f7325a4981c65610d5f3832aa363", (include_str "receiver.json").toUTF8.data.toList⟩
def report : Original := ⟨"sha256:32f435ef208cd31949df128e4ab2b8403a7d136a46245b064892004d94879136", (include_str "report.json").toUTF8.data.toList⟩

def documents : Documents := ⟨request, protocol, run, registration, receiver, report⟩

def targetSelection (material : Documents) : Selected := ⟨material.pins, "test-disturbance"⟩

def limits : Limits := {bytes := 32768, depth := 20, nodes := 8192, stringChars := 1024}

inductive Outcome where
  | accepted (imported storage : Band) (summary : Summary) (wholeReportStatus : String)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (selection : Selected) (material : Documents) : Outcome :=
  match check selection material limits with
  | .ok valid => .accepted valid.parsed.imported valid.parsed.ledger.storage valid.parsed.fireSummary valid.parsed.sourceStatus
  | .error failure => .rejected failure

#guard observe (targetSelection documents) documents = .accepted (5, 6) (-5, -4) ⟨(-1, 2), 2, .within⟩ "REJECTED"
#eval observe (targetSelection documents) documents

end GeoLean.Carbon.R01.PostfireCarbonBudgetFixture
