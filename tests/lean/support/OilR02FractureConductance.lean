import GeoLean.Oil.R02.FractureConductanceSource
import GeoLean.Language.V1.Parser

/-! The controlled producer retains its old flow after the aperture halves.
The same pressure plateaus make the changed-stage residual detectable. -/
namespace GeoLean.OilR02ConductanceFixture

open GeoLean.Oil.R02.FractureConductance GeoLean.Oil.R02.FractureConductanceSource

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

private def bytes := GeoLean.Language.V1.Parser.utf8Bytes
private def registration := bytes (include_str "../../fixtures/oil_r02_fracture_conductance/registration.json")
private def traceText := include_str "../../fixtures/oil_r02_fracture_conductance/trace.json"
private def resultText := include_str "../../fixtures/oil_r02_fracture_conductance/result.json"
private def selected : Selection :=
  ⟨"sha256:39138299f21f944f2dff0a48d5cb9bbb0368dfe2848d70274b13605d3e6a251a",
   ⟨"sha256:5b54f96bb4626b51e03331dc2fc73d6787d028ce207412813a16079cce27de09",
    "sha256:44f6728d5878d841be9aa4d0dd60a416d0cb3dbe74644b88f5714b3879ac13c3",
    "sha256:9b80800e8e5cc8073e26ef440cc01b2d8aac50ff9e9298f2b72e3d3bd1757d11"⟩⟩

private def scope : Scope :=
  ⟨"controlled-fracture", "port-segment", "local", "test-start", "same-elevation",
    "port-a", "port-b", "segment-normal", "through-flow", "continuous-liquid"⟩

private def windows : Stages Band := ⟨⟨0, 10⟩, ⟨20, 30⟩⟩

private def registered : Registration :=
  ⟨scope, windows, ⟨⟨1 / 1000, 1 / 1000⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1 / 100, 1 / 100⟩⟩, 0,
    selected.originals⟩

private def traced : Trace :=
  ⟨scope, windows,
    ⟨⟨⟨112, 112⟩, ⟨100, 100⟩, ⟨0, 0⟩, ⟨1 / 10000000, 1 / 10000000⟩⟩,
      ⟨⟨112, 112⟩, ⟨100, 100⟩, ⟨-1 / 2000, -1 / 2000⟩, ⟨1 / 10000000, 1 / 10000000⟩⟩⟩⟩

private def reported : Result := project selected registered traced

private theorem registrationDecoded :
    Wire.Fields.decodeBytes decodeRegistration registration wireLimits = some registered := by
  decide +kernel

private theorem traceDecoded :
    Wire.Fields.decodeBytes decodeTrace (bytes traceText) wireLimits = some traced := by
  decide +kernel

private theorem resultDecoded :
    Wire.Fields.decodeBytes decodeResult (bytes resultText) wireLimits = some reported := by
  decide +kernel

private def correct : Checked selected registration (bytes traceText) (bytes resultText) :=
  ⟨registered, traced, reported, registrationDecoded, traceDecoded, resultDecoded, by decide +kernel, rfl⟩

theorem exact_original_adverse_projection :
    (replay selected registration (bytes traceText) (bytes resultText)).map (fun checked =>
      (checked.result.stages.reference.decision, checked.result.stages.changed.expectedFlow,
       checked.result.stages.changed.residual, checked.result.decision)) =
    some (.within, ⟨1 / 80000000, 1 / 80000000⟩, ⟨7 / 80000000, 7 / 80000000⟩, .outside) := by
  rw [replay_eq_some correct]
  decide +kernel

private def optimistic : Result :=
  { reported with decision := .within, stages := { reported.stages with
      changed := { reported.stages.changed with decision := .within } } }

private def optimisticBytes := bytes (include_str "../../fixtures/oil_r02_fracture_conductance/optimistic-result.json")

private theorem optimisticDecoded :
    Wire.Fields.decodeBytes decodeResult optimisticBytes wireLimits = some optimistic := by
  decide +kernel

theorem optimistic_result_is_refused :
    replay selected registration (bytes traceText) optimisticBytes = none :=
  replay_refuses_mismatch registrationDecoded traceDecoded optimisticDecoded (by decide +kernel)

private def foreign : Trace := { traced with scope := { traced.scope with datum := "foreign-datum" } }
private def foreignBytes := bytes (include_str "../../fixtures/oil_r02_fracture_conductance/foreign-datum-trace.json")

private theorem foreignDecoded :
    Wire.Fields.decodeBytes decodeTrace foreignBytes wireLimits = some foreign := by
  decide +kernel

theorem substituted_pressure_datum_is_refused :
    replay selected registration foreignBytes (bytes resultText) = none :=
  replay_refuses_mismatch registrationDecoded foreignDecoded resultDecoded (by decide +kernel)

private def closed : Trace :=
  { traced with stages := { traced.stages with changed := { traced.stages.changed with
      opening := ⟨-1 / 1000, -1 / 1000⟩ } } }

private def closedBytes := bytes (include_str "../../fixtures/oil_r02_fracture_conductance/closed-aperture-trace.json")

private theorem closedDecoded :
    Wire.Fields.decodeBytes decodeTrace closedBytes wireLimits = some closed := by
  decide +kernel

theorem closed_aperture_is_refused :
    replay selected registration closedBytes (bytes resultText) = none :=
  replay_refuses_mismatch registrationDecoded closedDecoded resultDecoded (by decide +kernel)

theorem sign_indeterminate_drop_uses_all_corners :
    let geometry : Geometry := ⟨⟨1 / 1000, 1 / 1000⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1 / 100, 1 / 100⟩⟩
    let stage : Stage := ⟨⟨99, 103⟩, ⟨100, 100⟩, ⟨-1 / 2000, -1 / 2000⟩, ⟨0, 0⟩⟩
    (projectStage geometry 0 stage).expectedFlow = ⟨-1 / 480000000, 1 / 160000000⟩ ∧
    (projectStage geometry 0 stage).decision = .unresolved := by
  decide +kernel

#print axioms exact_original_adverse_projection
#print axioms optimistic_result_is_refused
#print axioms substituted_pressure_datum_is_refused
#print axioms closed_aperture_is_refused
#print axioms sign_indeterminate_drop_uses_all_corners

end GeoLean.OilR02ConductanceFixture
