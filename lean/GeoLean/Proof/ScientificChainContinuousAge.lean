import GeoLean.UQ.HistoricalUQ
import GeoLean.Wire.Graph.EnvelopeTypes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Replay the original continuous-age law and its componentwise historical
claims. Finite chronology and scientific qualification remain separate. -/
namespace GeoLean.Proof.ScientificChainContinuousAge

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.UQ.HistoricalUQ
open MeasureTheory

private def text? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def digest? (value : Value) : Option String := do
  let digest ← text? value
  if Graph.digestSyntax digest then some digest else none

private def rationalField? (bits : Nat) (fields : List (String × Value)) (key : String) : Option ℚ := do
  rational? bits (← field? fields key)

private def interval? (bits : Nat) (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  let lower ← rationalField? bits fields "lower"
  let upper ← rationalField? bits fields "upper"
  if lower ≤ upper then some ⟨lower, upper⟩ else none

private def affine? (bits : Nat) (value : Value) : Option Affine := do
  let fields ← object? ["slope", "intercept"] value
  some ⟨← rationalField? bits fields "slope", ← rationalField? bits fields "intercept"⟩

private def component? (bits : Nat) (value : Value) : Option Component := do
  let fields ← object? ["component_id", "history_id", "age_mode_id", "age_interval", "prior_density",
    "likelihood", "state"] value
  let item : Component := ⟨← text? (← field? fields "component_id"), ← text? (← field? fields "history_id"),
    ← text? (← field? fields "age_mode_id"), ← interval? bits (← field? fields "age_interval"),
    ← affine? bits (← field? fields "prior_density"), ← affine? bits (← field? fields "likelihood"),
    ← affine? bits (← field? fields "state")⟩
  if componentWellFormed item then some item else none

private def integration? (bits : Nat) (value : Value) : Option (IntegrationErrors × String) := do
  let fields ← object? ["age", "inverse", "prediction", "error_witness"] value
  let age ← rationalField? bits fields "age"
  let inverse ← rationalField? bits fields "inverse"
  let prediction ← rationalField? bits fields "prediction"
  let witness ← digest? (← field? fields "error_witness")
  if 0 ≤ age ∧ 0 ≤ inverse ∧ 0 ≤ prediction then some (⟨age, inverse, prediction⟩, witness) else none

private def separated (components : List Component) (history : String) : Bool :=
  let ordered := (components.filter fun item => item.historyId == history).mergeSort
    (fun first second => first.ageInterval.lower ≤ second.ageInterval.lower)
  decide (2 ≤ ordered.length ∧ (ordered.map Component.ageModeId).Nodup) &&
    (ordered.zip (ordered.drop 1)).all (fun (first, second) => first.ageInterval.upper < second.ageInterval.lower)

structure Law where
  sourceDigest : String
  errorWitness : String
  components : List Component
  integration : IntegrationErrors
  normalizer : ℚ
  normalizerPositive : 0 < normalizer
  normalizerExact : normalizer = (components.map unnormalizedMass).sum

private theorem sum_divide (values : List ℚ) (divisor : ℚ) :
    (values.map (fun value => value / divisor)).sum = values.sum / divisor := by
  induction values with
  | nil => simp
  | cons next rest ih => simp [ih, add_div]

theorem Law.normalized (law : Law) :
    (law.components.map (fun item => unnormalizedMass item / law.normalizer)).sum = 1 := by
  change (law.components.map ((fun value : ℚ => value / law.normalizer) ∘ unnormalizedMass)).sum = 1
  rw [← List.map_map, sum_divide, ← law.normalizerExact]
  exact div_self (ne_of_gt law.normalizerPositive)

/-- Decode the complete positive-mass component roster and verify the original
    age, state and weight claims using the shared rational antiderivatives. -/
def readLaw (bits : Nat) (historyIds : List String) (source : Value) : Option Law := do
  let fields ← object? ["kind", "source_digest", "integration_error", "components", "claim"] source
  literal? "independently-integrable-affine-age-history/v1" (← field? fields "kind")
  let sourceDigest ← digest? (← field? fields "source_digest")
  let .array raw ← field? fields "components" | none
  unless 2 ≤ raw.length && raw.length ≤ 128 do none
  let components ← raw.mapM (component? bits)
  let componentIds := components.map Component.componentId
  let histories := (components.map Component.historyId).eraseDups
  unless componentIds.Nodup && 2 ≤ histories.length && List.Perm histories historyIds &&
      histories.all (separated components) do none
  let (integration, errorWitness) ← integration? bits (← field? fields "integration_error")
  let normalizer := (components.map unnormalizedMass).sum
  let claim ← object? ["normalizer", "retained_components", "component_weights", "age_means", "age_enclosures",
    "state_means"] (← field? fields "claim")
  let claimedNormalizer ← rationalField? bits claim "normalizer"
  let claimedIds ← array? text? (← field? claim "retained_components")
  unless claimedNormalizer == normalizer && claimedIds == componentIds.mergeSort do none
  let weights ← object? componentIds (← field? claim "component_weights")
  let ageMeans ← object? componentIds (← field? claim "age_means")
  let ageEnclosures ← object? componentIds (← field? claim "age_enclosures")
  let stateMeans ← object? componentIds (← field? claim "state_means")
  if positive : 0 < normalizer then
    for item in components do
      let id := item.componentId
      let weight ← rationalField? bits weights id
      let age ← rationalField? bits ageMeans id
      let ageEnclosure ← interval? bits (← field? ageEnclosures id)
      let state ← rationalField? bits stateMeans id
      let mass := unnormalizedMass item
      let mean := ageNumerator item / mass
      unless weight == mass / normalizer && age == mean && ageEnclosure == enclosure mean integration.age &&
          state == stateNumerator item / mass do none
    return ⟨sourceDigest, errorWitness, components, integration, normalizer, positive, rfl⟩
  else none

structure ComponentProjection extends ComponentResult where
  ageInterval : Interval
  state : Affine
  inverseCompatibleAges : Option Interval
  unnormalizedInverseCompatibleMass : ℚ
  deriving DecidableEq

structure Replay where
  sourceDigest : String
  errorWitness : String
  components : List ComponentProjection
  integration : IntegrationErrors
  normalizer : ℚ
  modelConditionalCoverage : ℚ
  pointwiseModelConditionalCoverage : ℚ
  deriving DecidableEq

private def compatibleAges (support : Interval) (slope intercept nominal radius : ℚ) : Option Interval :=
  if slope = 0 then
    if |nominal - intercept| ≤ radius then some support else none
  else
    let left := (nominal - intercept - radius) / slope
    let right := (nominal - intercept + radius) / slope
    let lower := max support.lower (min left right)
    let upper := min support.upper (max left right)
    if lower ≤ upper then some ⟨lower, upper⟩ else none

private def project (law : Law) (inverse heldOut : Observation) (history : History) (item : Component) :
    ComponentProjection :=
  let result := componentResult history inverse heldOut law.integration law.normalizer item
  let inverseIntercept := inverse.observedValue - history.forcingGain * inverse.forcing - history.preservation
  let inverseSlope := -history.stateCoefficient
  let inverseRadius := inverse.observationError + history.forwardError + history.structuralError + law.integration.inverse
  let ages := compatibleAges item.ageInterval (inverseSlope * item.state.slope)
    (inverseIntercept + inverseSlope * item.state.intercept) history.uplift inverseRadius
  let density := densityQuadratic item
  let mass := (ages.map (fun band => integrateQuadratic density.1 density.2.1 density.2.2 band.lower band.upper)).getD 0
  ⟨result, item.ageInterval, item.state, ages, mass⟩

/-- Reopen both original continuous claim objects. Finite observations and
    histories are the enclosing investigation's already decoded originals. -/
def replay? (bits : Nat) (historicalUQ : Value) (histories : List History) (inverse heldOut : Observation) : Option Replay := do
  let fields ← object? ["format", "model", "chronology", "histories", "inverse_observation", "held_out", "claim",
    "continuous_reference", "continuous_claim"] historicalUQ
  literal? "scicert-historical-uq/0.1" (← field? fields "format")
  let law ← readLaw bits (histories.map History.historyId) (← field? fields "continuous_reference")
  let ids := law.components.map Component.componentId
  let claim ← object? ["retained_components", "inverse_enclosures", "prediction_enclosures",
    "model_conditional_coverage"] (← field? fields "continuous_claim")
  let retained ← array? text? (← field? claim "retained_components")
  unless retained == ids.mergeSort do none
  let inverses ← object? ids (← field? claim "inverse_enclosures")
  let predictions ← object? ids (← field? claim "prediction_enclosures")
  let components ← law.components.mapM fun item => do
    let history ← histories.find? (fun history => history.historyId == item.historyId)
    let result := project law inverse heldOut history item
    let inverseInterval ← interval? bits (← field? inverses item.componentId)
    let predictionInterval ← interval? bits (← field? predictions item.componentId)
    if result.inverse == inverseInterval && result.prediction == predictionInterval then some result else none
  let enclosedMass := ((components.filter (fun item => item.nominalUpliftEnclosed)).map
    (fun item => item.unnormalizedMass)).sum
  let coverage := enclosedMass / law.normalizer
  let declaredCoverage ← rationalField? bits claim "model_conditional_coverage"
  unless coverage == declaredCoverage do none
  let compatibleMass := (components.map ComponentProjection.unnormalizedInverseCompatibleMass).sum
  return ⟨law.sourceDigest, law.errorWitness, components, law.integration, law.normalizer,
    coverage, compatibleMass / law.normalizer⟩

theorem replay_source_meaning {bytes limits bits histories inverse heldOut replayed}
    (passed : decodeBytes (fun value => replay? bits value histories inverse heldOut) bytes limits = some replayed) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      replay? bits value histories inverse heldOut = some replayed :=
  decodeBytes_sound passed

theorem affine_density_mass_integral (item : Component) :
    (unnormalizedMass item : ℝ) =
      ∫ age in (item.ageInterval.lower : ℝ)..(item.ageInterval.upper : ℝ),
        ((item.prior.slope : ℝ) * age + item.prior.intercept) *
        ((item.likelihood.slope : ℝ) * age + item.likelihood.intercept) := by
  have expansion : (fun age : ℝ =>
      ((item.prior.slope : ℝ) * age + item.prior.intercept) *
      ((item.likelihood.slope : ℝ) * age + item.likelihood.intercept)) =
      fun age : ℝ => ((item.prior.slope : ℝ) * item.likelihood.slope) * age ^ 2 +
        (((item.prior.slope : ℝ) * item.likelihood.intercept +
          (item.prior.intercept : ℝ) * item.likelihood.slope) * age +
          (item.prior.intercept : ℝ) * item.likelihood.intercept) := by
    funext age
    ring
  rw [expansion,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id, intervalIntegral.integral_const]
  simp only [unnormalizedMass, densityQuadratic, integrateQuadratic, smul_eq_mul]
  push_cast
  ring

#print axioms Law.normalized
#print axioms replay_source_meaning
#print axioms affine_density_mass_integral

end GeoLean.Proof.ScientificChainContinuousAge
