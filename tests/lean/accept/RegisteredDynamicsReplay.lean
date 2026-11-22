import GeoLean.Dynamics.RegisteredReplay

namespace GeoLean.RegisteredDynamicsReplayFixture

open GeoLean.Dynamics.RegisteredReplay
open GeoLean.Dynamics

private def raw (text : String) : Bytes := text.toUTF8.data.toList
private def nonlinearDemand := include_str "../../fixtures/vector_quadratic_trajectory/request.json"
private def nonlinearSolver := include_str "../../fixtures/vector_quadratic_trajectory/solver.json"
private def odeSource := include_str "../../fixtures/registered_dynamics/affine-ode.json"
private def exchangeSource := include_str "../../fixtures/registered_dynamics/exchange.json"

private def budget : Budget := ⟨{bytes := 4096}, ⟨4096, 2, 4, 3, 130⟩⟩

private def odeDemand : ForcedODE.Selection :=
  ⟨{ model := ⟨⟨0, 0, 1⟩, ⟨0, 0, 0⟩, ⟨⟨-1, 0⟩, ⟨2, 4⟩⟩⟩
     initial := ⟨0, ⟨0, 2⟩, 1, 0, 0⟩
     finalTime := 1
     degree := 2
     growthLimit := 1
     numericalLimit := 0
     slowForcing := true
     stages := [⟨0, 1, 2, ⟨1, 1, 1⟩⟩]
     observationTimes := [0, 1]
     outputMaps := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩⟩ }, 256, 256, 0⟩

private def exchangeDemand : CoupledExchangeHistory.Selection :=
  ⟨⟨"selected-clock-0-1-2", 20⟩, ⟨"original-initial-candidate-field", 32⟩, ![2, 1], 0, 2, 2,
    [⟨⟨⟨"model-1", 7⟩, ⟨"first-consumption", 17⟩, 0, 1⟩,
      ⟨![1, 1 / 2], ![1 / 2, 1 / 2], ![0, 0]⟩⟩,
     ⟨⟨⟨"model-2", 7⟩, ⟨"second-consumption", 18⟩, 1, 2⟩,
      ⟨![1 / 2, 1], ![2, -1 / 2], ![1, 0]⟩⟩]⟩

private def quadraticRequest : Request := .quadratic (raw nonlinearDemand) (raw nonlinearSolver)
private def odeRequest : Request := .forcedODE odeDemand (raw odeSource)
private def exchangeRequest : Request := .affineExchange 256 exchangeDemand ![2, 5 / 4] (raw exchangeSource)

private def measured (request : Request) : Option Workload :=
  ((check budget request).map fun certificate => certificate.work).toOption

#guard measured quadraticRequest == some ⟨1878, 2, 4, 1, 130⟩
#guard measured odeRequest == some ⟨2369, 1, 3, 2, 3⟩
#guard measured exchangeRequest == some ⟨1005, 2, 2, 3, 0⟩

private def quadraticOutput : Option (ℚ × ℚ) :=
  (check budget quadraticRequest).toOption.map fun certificate =>
    let native := (show QuadraticCertificate budget (raw nonlinearDemand) (raw nonlinearSolver) from certificate).checked
    (native.claim.second.next0, native.demand.maximumError)

#guard quadraticOutput == some (37256201209505809913601 / 67108864000000000000000, 1 / 3)

private def odeOutput : Option (ℚ × ℚ × ℚ × ℚ) :=
  (check budget odeRequest).toOption.map fun certificate =>
    let native := show ForcedODE.Certificate budget odeDemand (raw odeSource) from certificate
    (native.result.final.value.slow, native.result.final.value.fast,
      native.original.history.model.lipschitz, native.result.maxRadius)

#guard odeOutput == some (1, 2, 0, 0)

private def exchangeOutput : Option (ℚ × ℚ × ℚ) :=
  (check budget exchangeRequest).toOption.bind fun certificate =>
    let native := show ExchangeCertificate budget 256 exchangeDemand ![2, 5 / 4] (raw exchangeSource) from certificate
    native.inputs.reported.getLast?.map fun terminal =>
      (terminal.reference 0, terminal.candidate 0, terminal.channels.interface 0)

#guard exchangeOutput == some (21 / 4, 29 / 4, 1 / 4)

theorem executed_profiles_have_exact_budget_evidence {request : Request}
    (certificate : Certificate budget request) : certificate.work.Fits budget :=
  certificate.work_fits

theorem compiled_ode_result_retains_its_continuous_enclosure
    (certificate : Certificate budget odeRequest) :
    let native := show ForcedODE.Certificate budget odeDemand (raw odeSource) from certificate
    native.original.history.ContinuousEnclosure native.result ∧ native.result.maxRadius ≤ 0 := by
  let native := show ForcedODE.Certificate budget odeDemand (raw odeSource) from certificate
  exact native.sound.2.2

#print axioms executed_profiles_have_exact_budget_evidence
#print axioms compiled_ode_result_retains_its_continuous_enclosure

end GeoLean.RegisteredDynamicsReplayFixture
