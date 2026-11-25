import GeoLean.Dynamics.RegisteredReplay

namespace GeoLean.CoupledExchangeOriginalFixture

open GeoLean.Dynamics.CoupledExchangeHistory
open GeoLean.Dynamics.RegisteredReplay

def packet : Bytes :=
  (include_str "../../fixtures/registered_dynamics/exchange.json").toUTF8.data.toList

def selected : Selection :=
  ⟨⟨"selected-clock-0-1-2", 20⟩, ⟨"original-initial-candidate-field", 32⟩, ![2, 1], 0, 2, 2,
    [⟨⟨⟨"model-1", 7⟩, ⟨"first-consumption", 17⟩, 0, 1⟩,
      ⟨![1, 1 / 2], ![1 / 2, 1 / 2], ![0, 0]⟩⟩,
     ⟨⟨⟨"model-2", 7⟩, ⟨"second-consumption", 18⟩, 1, 2⟩,
      ⟨![1 / 2, 1], ![2, -1 / 2], ![1, 0]⟩⟩]⟩

def cap : State := ![2, 5 / 4]

def budget : Budget := ⟨{bytes := 1005}, ⟨1005, 2, 2, 3, 0⟩⟩

/-- The first stale delivery adds interface error without solver error. The
second delivery is current and still inherits the propagated first error. -/
def expected : List Checkpoint :=
  [⟨![2, 1], ![3, 1], ⟨![1, 0], ![0, 0], ![0, 0]⟩⟩,
   ⟨![5 / 2, 3 / 2], ![4, 2], ⟨![1, 1 / 2], ![0, 0], ![1 / 2, 0]⟩⟩,
   ⟨![21 / 4, 1 / 4], ![29 / 4, 0], ⟨![3 / 2, 1], ![1 / 4, 0], ![1 / 4, 1 / 4]⟩⟩]

def admittedOutput : Option (List Checkpoint × Workload) :=
  (GeoLean.Dynamics.RegisteredReplay.check budget (.affineExchange 256 selected cap packet)).toOption.map
    fun (certificate : ExchangeCertificate budget 256 selected cap packet) =>
      (certificate.inputs.reported, exchangeWork packet certificate.inputs)

#guard decide (admittedOutput = some (expected, ⟨1005, 2, 2, 3, 0⟩))

end GeoLean.CoupledExchangeOriginalFixture
