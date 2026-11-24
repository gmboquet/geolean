import GeoLean.Flooding.R03.ChangedInputSource
import GeoLean.Validation.CoDatumFloodComparison

/-! The registered two-node Flooding R03 endpoint and survey graph, restricted
to one selected final-depth cell. Digest computation, custody and physical
meaning of both enclosing bands belong to the independently checked premises. -/
namespace GeoLean.Proof.FloodingR03SurveyGraph

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Foundation
open GeoLean.Foundation.HydraulicWitnessApplicability (Original Originals Context)
open GeoLean.Validation.CoDatumFloodObservation (DepthRange discrepancyRange discrepancy_sound)
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open GeoLean.Flooding.R03.ChangedInputSource (decodeFinalDepth)

structure Selection where
  graph : String
  environment : String
  endpointClaim : String
  endpointReport : String
  endpointInventory : String
  surveyRequest : String
  surveyClaim : String
  surveyReport : String
  survey : String
  cell : String

structure Documents where
  graph : Original
  endpointClaim : Original
  surveyRequest : Original
  surveyClaim : Original
  survey : Original

private def str := Value.string

private def attachment (kind digest : String) : Value :=
  .object [("kind", str kind), ("digest", str digest)]

/-- The fixed node roster is part of the claim. Comparison with this original
graph requires the mandatory, exact predecessor edge, including its attachments. -/
def expectedGraph (selected : Selection) (request model mesh witness : String) : Value :=
  let backend := Value.object [("identity", str "strict-lean/approved-native"),
    ("environment_sha256", str selected.environment)]
  let endpoint := Value.object [
    ("node_id", str "endpoints"), ("profile", str "flood-wet-dry-endpoints/v1"), ("backend", backend),
    ("required", .bool true), ("selected", .bool false), ("source_sha256", str request),
    ("claim_sha256", str selected.endpointClaim),
    ("attachments", .array [attachment "mesh" mesh, attachment "model" model, attachment "witness" witness]),
    ("dependencies", .array [])]
  let edge := Value.object [("dependency_id", str "survey-endpoints"), ("node_id", str "endpoints"),
    ("relation", str "uses-wet-dry-endpoints/v1"), ("source_sha256", str request),
    ("claim_sha256", str selected.endpointClaim), ("attachments_sha256", str selected.endpointInventory)]
  let survey := Value.object [
    ("node_id", str "survey"), ("profile", str "flood-wet-dry-field-comparison/v1"), ("backend", backend),
    ("required", .bool true), ("selected", .bool true), ("source_sha256", str selected.surveyRequest),
    ("claim_sha256", str selected.surveyClaim), ("attachments", .array [attachment "survey" selected.survey]),
    ("dependencies", .array [edge])]
  .object [("format", str "scicert-native-evidence-graph/0.1"), ("graph_id", str "flooding/wet-dry-survey/v1"),
    ("nodes", .array [endpoint, survey])]

private def exactClaim (format request reportField report : String) (value : Value) : Option Unit := do
  let fields ← object? ["format", "request_sha256", reportField] value
  literal? format (← field? fields "format")
  literal? request (← field? fields "request_sha256")
  literal? report (← field? fields reportField)

def decodeEndpointClaim (selected : Selection) (request : String) : Value → Option Unit :=
  exactClaim "scicert-native-flood-wet-dry-endpoints-claim/1" request
    "endpoint_report_sha256" selected.endpointReport

def decodeSurveyClaim (selected : Selection) : Value → Option Unit :=
  exactClaim "scicert-native-flood-wet-dry-field-comparison-claim/1" selected.surveyRequest
    "field_report_sha256" selected.surveyReport

def decodeSurveyRequest (selected : Selection) (request : String) (value : Value) : Option ℚ := do
  let fields ← object? ["format", "endpoint_request_sha256", "endpoint_report_sha256", "survey_sha256",
    "depth_tolerances_m", "extent_tolerance_m2"] value
  literal? "scicert-flood-wet-dry-field-comparison-request/1" (← field? fields "format")
  literal? request (← field? fields "endpoint_request_sha256")
  literal? selected.endpointReport (← field? fields "endpoint_report_sha256")
  literal? selected.survey (← field? fields "survey_sha256")
  let .object depths ← field? fields "depth_tolerances_m" | none
  let tolerance ← field? depths selected.cell >>= rational? 96
  guard (0 ≤ tolerance)
  return tolerance

private def matchesNumber (expected : ℚ) (value : Value) : Option Unit := do
  let actual ← rational? 96 value
  guard (actual = expected)

def decodeSurvey (cell mesh : String) (context : Context) (value : Value) : Option Band := do
  let fields ← object? ["format", "frame", "vertical_datum", "time_epoch", "mesh_sha256", "time_s", "wet_depth_m",
    "cell_mean_depth_m", "inundated_area_m2"] value
  literal? "scicert-flood-wet-dry-survey/1" (← field? fields "format")
  literal? context.scope.frame (← field? fields "frame")
  literal? context.scope.verticalDatum (← field? fields "vertical_datum")
  literal? context.scope.timeEpoch (← field? fields "time_epoch")
  literal? mesh (← field? fields "mesh_sha256")
  matchesNumber context.scope.finish (← field? fields "time_s")
  matchesNumber context.wetDepth (← field? fields "wet_depth_m")
  let .object depths ← field? fields "cell_mean_depth_m" | none
  let [lower, upper] ← field? depths cell >>= array? (rational? 96) | none
  guard (0 ≤ lower ∧ lower ≤ upper)
  return (lower, upper)

private def originalsMatch (selected : Selection) (original : Documents) : Prop :=
  original.graph.measuredDigest = selected.graph ∧ original.endpointClaim.measuredDigest = selected.endpointClaim ∧
    original.surveyRequest.measuredDigest = selected.surveyRequest ∧
    original.surveyClaim.measuredDigest = selected.surveyClaim ∧ original.survey.measuredDigest = selected.survey

private instance (selected : Selection) (original : Documents) : Decidable (originalsMatch selected original) := by
  unfold originalsMatch
  infer_instance

structure Checked (selected : Selection) (original : Documents)
    {hydraulicSelection : HydraulicWitnessApplicability.Selection} {hydraulicRaw : Originals} {limits : Limits}
    (run : HydraulicWitnessApplicability.Checked hydraulicSelection hydraulicRaw limits) where
  exact_originals : originalsMatch selected original
  graph : HydraulicWitnessApplicability.Decoded some original.graph limits
  graph_exact : Canonical.normalizeFast graph.val = Canonical.normalizeFast
    (expectedGraph selected hydraulicSelection.endpoint run.endpoint.val.model run.endpoint.val.mesh hydraulicSelection.witness)
  endpoint_claim : decodeBytes (decodeEndpointClaim selected hydraulicSelection.endpoint)
    original.endpointClaim.contents limits = some ()
  survey_claim : decodeBytes (decodeSurveyClaim selected) original.surveyClaim.contents limits = some ()
  tolerance : HydraulicWitnessApplicability.Decoded (decodeSurveyRequest selected hydraulicSelection.endpoint)
    original.surveyRequest limits
  predicted : HydraulicWitnessApplicability.Decoded (decodeFinalDepth selected.cell) hydraulicRaw.witness limits
  measured : HydraulicWitnessApplicability.Decoded
    (decodeSurvey selected.cell run.endpoint.val.mesh run.endpoint.val.context) original.survey limits

inductive Failure where
  | originalMismatch | graphRejected | graphMismatch | endpointClaimMismatch | surveyClaimMismatch
  | surveyRequestMismatch | selectedDepthMissing | surveyScopeMismatch
  deriving DecidableEq, Repr

private def require (p : Prop) [Decidable p] (failure : Failure) : Except Failure (PLift p) :=
  if proof : p then .ok ⟨proof⟩ else .error failure

private def read {α : Type} (decoder : Value → Option α) (input : Original) (limits : Limits) (failure : Failure) :
    Except Failure (HydraulicWitnessApplicability.Decoded decoder input limits) :=
  match exact : decodeBytes decoder input.contents limits with
  | none => .error failure
  | some result => .ok ⟨result, exact⟩

def check (selected : Selection) (original : Documents)
    {hydraulicSelection : HydraulicWitnessApplicability.Selection} {hydraulicRaw : Originals} {limits : Limits}
    (run : HydraulicWitnessApplicability.Checked hydraulicSelection hydraulicRaw limits) :
    Except Failure (Checked selected original run) := do
  let pins ← require (originalsMatch selected original) .originalMismatch
  let graph ← read some original.graph limits .graphRejected
  let edge ← require (Canonical.normalizeFast graph.val = Canonical.normalizeFast
    (expectedGraph selected hydraulicSelection.endpoint run.endpoint.val.model run.endpoint.val.mesh hydraulicSelection.witness))
    .graphMismatch
  let endpoint ← read (decodeEndpointClaim selected hydraulicSelection.endpoint) original.endpointClaim
    limits .endpointClaimMismatch
  let surveyClaim ← read (decodeSurveyClaim selected) original.surveyClaim limits .surveyClaimMismatch
  let tolerance ← read (decodeSurveyRequest selected hydraulicSelection.endpoint) original.surveyRequest
    limits .surveyRequestMismatch
  let predicted ← read (decodeFinalDepth selected.cell) hydraulicRaw.witness limits .selectedDepthMissing
  let measured ← read (decodeSurvey selected.cell run.endpoint.val.mesh run.endpoint.val.context)
    original.survey limits .surveyScopeMismatch
  return ⟨pins.down, graph, edge.down,
    by cases endpoint with | mk result exact => cases result; exact exact,
    by cases surveyClaim with | mk result exact => cases result; exact exact, tolerance, predicted, measured⟩

theorem Checked.exact_graph_edge {selected original hydraulicSelection hydraulicRaw limits}
    {run : HydraulicWitnessApplicability.Checked hydraulicSelection hydraulicRaw limits}
    (proof : Checked selected original run) :
    ∃ value, Grammar.ByteDocument original.graph.contents value ∧
      Grammar.Admissible limits original.graph.contents value ∧
      Canonical.normalizeFast value = Canonical.normalizeFast
        (expectedGraph selected hydraulicSelection.endpoint run.endpoint.val.model run.endpoint.val.mesh
          hydraulicSelection.witness) := by
  obtain ⟨value, grammar, bounded, exact⟩ := decodeBytes_sound proof.graph.property
  have same : value = proof.graph.val := Option.some.inj exact
  refine ⟨value, grammar, bounded, ?_⟩
  rw [same]
  exact proof.graph_exact

def observedRange (band : Band) : DepthRange := ⟨band.1, some band.2⟩

def Checked.discrepancy {selected original hydraulicSelection hydraulicRaw limits}
    {run : HydraulicWitnessApplicability.Checked hydraulicSelection hydraulicRaw limits}
    (proof : Checked selected original run) : DepthRange :=
  discrepancyRange proof.predicted.val (observedRange proof.measured.val)

def Checked.decision {selected original hydraulicSelection hydraulicRaw limits}
    {run : HydraulicWitnessApplicability.Checked hydraulicSelection hydraulicRaw limits}
    (proof : Checked selected original run) : Decision :=
  proof.discrepancy.decision proof.tolerance.val

theorem Checked.depth_comparison_sound {selected original hydraulicSelection hydraulicRaw limits}
    {run : HydraulicWitnessApplicability.Checked hydraulicSelection hydraulicRaw limits}
    (proof : Checked selected original run) {model survey : ℝ} (modelBound : model ∈ realBand proof.predicted.val)
    (surveyBound : (observedRange proof.measured.val).Contains survey) :
    (proof.decision = .within → |survey - model| ≤ (proof.tolerance.val : ℝ)) ∧
    (proof.decision = .rejected → (proof.tolerance.val : ℝ) < |survey - model|) := by
  have enclosed : proof.discrepancy.Contains |survey - model| :=
    discrepancy_sound proof.predicted.val _ modelBound surveyBound
  exact ⟨proof.discrepancy.within_sound _ enclosed, proof.discrepancy.rejection_sound _ enclosed⟩

#print axioms Checked.exact_graph_edge
#print axioms Checked.depth_comparison_sound

end GeoLean.Proof.FloodingR03SurveyGraph
