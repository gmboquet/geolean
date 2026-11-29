import GeoLean.Proof.ScientificChainContinuousAge
import GeoLean.UQ.HistoricalUQSource

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.UQ.HistoricalUQ
open GeoLean.Proof.ScientificChainContinuousAge

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private def limits : Limits := ⟨100000, 64, 20000, 2048⟩
private def fixture := include_str "../../fixtures/historical-identification-continuous.json"
private def bytes := fixture.toUTF8.data.toList

private def lookup (value : Value) (key : String) : Option Value := do
  let .object fields := value | none
  field? fields key

private def originalInverse? (raw : Value) : Option Observation := do
  let fields ← object? ["observed_value", "observation_error", "forcing", "source_digest"] raw
  some ⟨← rational? 256 (← field? fields "observed_value"),
    ← rational? 256 (← field? fields "observation_error"), ← rational? 256 (← field? fields "forcing"),
    ← GeoLean.UQ.HistoricalUQSource.digest? (← field? fields "source_digest")⟩

private def selected (original : Value) : Option Replay := do
  let (first, second) ← GeoLean.UQ.HistoricalUQSource.decodeHistories (← lookup original "histories")
  let inverse ← originalInverse? (← lookup original "inverse_observation")
  let heldOut ← GeoLean.UQ.HistoricalUQSource.decodeObservation false (← lookup original "held_out")
  replay? 256 original [first, second] inverse heldOut

private def source := decodeBytes (fun root => lookup root "historical_uq") bytes limits
private def accepted := source.bind selected

#guard (accepted.map Replay.normalizer) == some 5
#guard (accepted.map Replay.integration) == some ⟨1/20, 1/20, 1/20⟩
#guard (accepted.map Replay.modelConditionalCoverage) == some 1
#guard (accepted.map Replay.pointwiseModelConditionalCoverage) == some 1
#guard (accepted.map (fun project => project.components.map (fun row => row.componentId))) ==
  some ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
#guard (accepted.map (fun project => project.components.map (fun row => row.historyId))) ==
  some ["gradual-uplift", "gradual-uplift", "rapid-uplift", "rapid-uplift"]
#guard (accepted.map (fun project => project.components.map (fun row => row.ageModeId))) ==
  some ["early", "late", "early", "late"]
#guard (accepted.map (fun project => project.components.map (fun row => row.unnormalizedMass))) == some [3/2, 1, 3/2, 1]
#guard (accepted.map (fun project => project.components.map (fun row => row.posteriorWeight))) == some [3/10, 1/5, 3/10, 1/5]
#guard (accepted.map (fun project => project.components.map (fun row => row.ageEnclosure))) ==
  some [⟨91/180, 109/180⟩, ⟨49/20, 51/20⟩, ⟨91/180, 109/180⟩, ⟨49/20, 51/20⟩]
#guard (accepted.map (fun project => project.components.map (fun row => row.stateEnclosure))) ==
  some [⟨1/2, 3/5⟩, ⟨1/2, 3/5⟩, ⟨1, 11/10⟩, ⟨1, 11/10⟩]
#guard (accepted.map (fun project => project.components.map (fun row => row.inverse))) ==
  some [⟨3/5, 13/10⟩, ⟨3/5, 13/10⟩, ⟨9/2, 109/20⟩, ⟨9/2, 109/20⟩]
#guard (accepted.map (fun project => project.components.map (fun row => row.prediction))) ==
  some [⟨29/5, 63/10⟩, ⟨29/5, 63/10⟩, ⟨133/20, 37/5⟩, ⟨133/20, 37/5⟩]
#guard (accepted.map (fun project => project.components.map (fun row => row.heldOutCompatible))) ==
  some [false, false, true, true]

private def change (key : String) (edit : Value → Value) : Value → Value
  | .object rows => .object (rows.map fun (name, item) => (name, if name == key then edit item else item))
  | item => item

private def band (lower upper : String) : Value :=
  .object [("lower", .string lower), ("upper", .string upper)]

private def replaceGradualInverse : Value → Value :=
  change "gradual-early" (fun _ => band "7/20" "21/20") ∘ change "gradual-late" (fun _ => band "7/20" "21/20")

private def replaceRapidInverse : Value → Value :=
  change "rapid-early" (fun _ => band "17/4" "26/5") ∘ change "rapid-late" (fun _ => band "17/4" "26/5")

private def clipped := (source.map (
  change "inverse_observation" (change "observed_value" (fun _ => .string "31/4")) ∘
  change "continuous_claim" (change "inverse_enclosures" (replaceGradualInverse ∘ replaceRapidInverse)))).bind selected

-- Component-level containment can accompany a strict pointwise subinterval.
#guard (clipped.map Replay.modelConditionalCoverage) == some 1
#guard (clipped.map Replay.pointwiseModelConditionalCoverage) == some (29/40)
#guard (clipped.map (fun project => project.components.map (fun row => row.inverseCompatibleAges))) ==
  some [some ⟨0, 1/2⟩, some ⟨2, 5/2⟩, some ⟨0, 1⟩, some ⟨2, 3⟩]
#guard (clipped.map (fun project => project.components.map (fun row => row.unnormalizedInverseCompatibleMass))) ==
  some [5/8, 1/2, 3/2, 1]

private def secondComponent (edit : Value → Value) : Value → Value
  | .array (first :: second :: rest) => .array (first :: edit second :: rest)
  | item => item

private def alterLaw (edit : Value → Value) : Option Replay :=
  (source.map (change "continuous_reference" edit)).bind selected

private def editSecond (edit : Value → Value) : Value → Value := change "components" (secondComponent edit)

#guard !(alterLaw (editSecond (change "age_mode_id" (fun _ => .string "early")))).isSome
#guard !(alterLaw (editSecond (change "age_interval" (fun _ => band "1/1" "3/1")))).isSome
#guard !(alterLaw (editSecond (change "history_id" (fun _ => .string "another-history")))).isSome
#guard !(alterLaw (editSecond (change "component_id" (fun _ => .string "gradual-early")))).isSome
#guard !(alterLaw (editSecond (change "prior_density" (change "intercept" (fun _ => .string "-1/1"))))).isSome
#guard !(alterLaw (editSecond (change "prior_density" (change "intercept" (fun _ => .string "0/1"))))).isSome
#guard !(alterLaw (change "integration_error" (change "error_witness" (fun _ => .string "invalid")))).isSome
#guard !(alterLaw (change "integration_error" (change "inverse" (fun _ => .string "-1/1")))).isSome
#guard !(alterLaw (change "claim" (change "normalizer" (fun _ => .string "6/1")))).isSome
#guard !(alterLaw (change "claim" (change "component_weights" (change "gradual-early" (fun _ => .string "1/1"))))).isSome
#guard !(alterLaw (change "claim" (change "age_enclosures" (change "gradual-early" (fun _ => band "0/1" "1/1"))))).isSome
#guard !(alterLaw (change "claim" (change "state_means" (change "gradual-early" (fun _ => .string "0/1"))))).isSome

private def alterClaim (edit : Value → Value) : Option Replay :=
  (source.map (change "continuous_claim" edit)).bind selected

#guard !(alterClaim (change "inverse_enclosures" (change "gradual-early" (fun _ => band "0/1" "1/1")))).isSome
#guard !(alterClaim (change "prediction_enclosures" (change "gradual-early" (fun _ => band "0/1" "1/1")))).isSome
#guard !(alterClaim (change "model_conditional_coverage" (fun _ => .string "0/1"))).isSome
#guard !((source.map (change "continuous_claim" (fun _ => .object []))).bind selected).isSome
