import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Choose.Basic

/-! Exact original-document calculations for a finite fossil observation law.
The acquisition contents and biological validity of the law are separate premises. -/
namespace GeoLean.Proof.FossilObservationSource

open GeoLean.Wire GeoLean.Wire.Fields

private def text? : Value → Option String
  | .string text => if text.isEmpty then none else some text
  | _ => none

private def digest? (value : Value) : Option String := do
  let text ← text? value
  if Graph.digestSyntax text then some text else none

private def bool? : Value → Option Bool
  | .bool flag => some flag
  | _ => none

private def probability? (bits : Nat) (value : Value) : Option ℚ := do
  let p ← rational? bits value
  if 0 ≤ p ∧ p ≤ 1 then some p else none

private def probabilityRow? (bits : Nat) (keys : List String) (value : Value) : Option (List (String × ℚ)) := do
  let fields ← object? keys value
  let row ← fields.mapM fun (key, raw) => do some (key, ← probability? bits raw)
  if (row.map Prod.snd).sum = 1 then some (row.mergeSort (fun a b => a.1 ≤ b.1)) else none

def documentFields? (value : Value) : Option (List (String × Value)) := do
  let fields ← object? ["format", "model", "latent_states", "observation_processes", "taxonomic_model",
    "prediction_coverage", "observations", "claim"] value
  literal? "scicert-fossil-observations/0.1" (← field? fields "format")
  some fields

def observationFields? (value : Value) : Option (List (String × Value)) :=
  let keys := ["observation_id", "process_id", "partition", "dependence", "specimen_group", "site_group",
    "source_family", "deposit", "laboratory", "instrument", "preservation_regime", "recovered",
    "observed_count_interval", "observed_class_distribution", "observation_likelihood_digest", "source_digest"]
  (object? keys value).orElse fun _ => object? ("acquisition_attachment" :: keys) value

private def limitedArray? (minimum maximum : Nat) : Value → Option (List Value)
  | .array entries => if minimum ≤ entries.length ∧ entries.length ≤ maximum then some entries else none
  | _ => none

structure CountInterval where
  lower : Nat
  upper : Nat
  deriving DecidableEq

private def count? : Value → Option Nat
  | .integer count => if 0 ≤ count then some count.toNat else none
  | _ => none

def countInterval? (value : Value) : Option CountInterval := do
  let fields ← object? ["lower", "upper"] value
  let lower ← count? (← field? fields "lower")
  let upper ← count? (← field? fields "upper")
  if lower ≤ upper then some ⟨lower, upper⟩ else none

private structure LatentState where
  id : String
  taxon : String
  individuals : Nat

private def latentState? (value : Value) : Option LatentState := do
  let fields ← object? ["state_id", "taxon_id", "individual_count", "source_digest"] value
  let id ← text? (← field? fields "state_id")
  let taxon ← text? (← field? fields "taxon_id")
  let individuals ← natural? 128 (← field? fields "individual_count")
  let _ ← digest? (← field? fields "source_digest")
  if 0 < individuals then some ⟨id, taxon, individuals⟩ else none

private structure Process where
  id : String
  state : LatentState
  probability : ℚ
  threshold : Nat
  classError : ℚ
  missingness : String
  missingnessSource : String
  source : String

private def process? (bits : Nat) (states : List LatentState) (value : Value) : Option Process := do
  let fields ← object? ["process_id", "state_id", "stage_probabilities", "detection_limit",
    "classification_error", "missingness_mechanism", "missingness_source_digest", "source_digest"] value
  let id ← text? (← field? fields "process_id")
  let stateId ← text? (← field? fields "state_id")
  let state ← states.find? (fun row => row.id == stateId)
  let limit ← natural? state.individuals (← field? fields "detection_limit")
  let stageFields ← object? ["deposition", "transport", "preservation", "diagenesis",
    "exposure", "collection", "detection"] (← field? fields "stage_probabilities")
  let stages ← stageFields.mapM fun (_, entry) => probability? bits entry
  let error ← probability? bits (← field? fields "classification_error")
  let missingness ← text? (← field? fields "missingness_mechanism")
  unless missingness == "mnar-preservation-detection/v1" || missingness == "missing-completely-at-random/v1" do none
  let missingnessSource ← digest? (← field? fields "missingness_source_digest")
  let source ← digest? (← field? fields "source_digest")
  some ⟨id, state, stages.foldl (· * ·) 1, limit, error, missingness, missingnessSource, source⟩

private structure Taxonomy where
  classes : List String
  confusion : Value

private def taxonomy? (value : Value) : Option Taxonomy := do
  let fields ← object? ["classes", "unknown_class_policy", "confusion", "source_digest"] value
  literal? "explicit-retention/v1" (← field? fields "unknown_class_policy")
  let _ ← digest? (← field? fields "source_digest")
  let classes ← array? text? (← field? fields "classes")
  unless 2 ≤ classes.length && classes.length ≤ 32 && classes.Nodup && classes.contains "unknown" do none
  some ⟨classes, ← field? fields "confusion"⟩

private def taxonomyRow? (bits : Nat) (classes : List String) (value : Value) : Option (List (String × ℚ)) := do
  let row ← probabilityRow? bits classes value
  let unknown ← row.lookup "unknown"
  if 0 < unknown then some row else none

private def classCheck? (bits : Nat) (classes : List String) (reference : List (String × ℚ)) (error : ℚ)
    (interval : CountInterval) (value : Value) : Option (Option ((List (String × ℚ)) × Bool)) := do
  if interval.upper = 0 then
    let .null := value | none
    some none
  else
    let measured ← probabilityRow? bits classes value
    let checks ← measured.mapM fun (label, actual) => do
      let expected ← reference.lookup label
      some (decide (max 0 (expected - error) ≤ actual ∧ actual ≤ min 1 (expected + error)))
    some (some (measured, checks.all id))

private def registeredPointMass (n : Nat) (p : ℚ) (limit point : Nat) : ℚ :=
  let mass := fun k => (n.choose k : ℚ) * p ^ k * (1 - p) ^ (n - k)
  if point = 0 then ((List.range (max 1 limit)).map mass).sum
  else if limit ≤ point ∧ point ≤ n then mass point else 0

private def uniqueRow? (entries : List Value) (key id : String) : Option Value := do
  let matching := entries.filter fun entry => match entry with
    | .object fields => (field? fields key).bind text? == some id
    | _ => false
  let [matched] := matching | none
  some matched

/-- The remap can retain its point scope even while a separate study report
    checks other rows, missingness and complete claims. -/
def selectedPointMass? (bits : Nat) (document observation : List (String × Value)) (point : Nat) :
    Option ℚ := do
  let processId ← text? (← field? observation "process_id")
  let processes ← limitedArray? 1 128 (← field? document "observation_processes")
  let original ← uniqueRow? processes "process_id" processId
  let .object fields := original | none
  let stateId ← text? (← field? fields "state_id")
  let states ← limitedArray? 1 64 (← field? document "latent_states")
  let state ← latentState? (← uniqueRow? states "state_id" stateId)
  let law ← process? bits [state] original
  let taxonomy ← taxonomy? (← field? document "taxonomic_model")
  let .object confusion := taxonomy.confusion | none
  let expected ← taxonomyRow? bits taxonomy.classes (← field? confusion state.taxon)
  let measured ← classCheck? bits taxonomy.classes expected law.classError ⟨point, point⟩
    (← field? observation "observed_class_distribution")
  if measured.any (fun matchResult => !matchResult.2) then none
  else some (registeredPointMass state.individuals law.probability law.threshold point)

structure Prediction where
  id : String
  stateId : String
  detectionProbability : ℚ
  mass : List (Nat × ℚ)
  occurrence : ℚ
  mean : ℚ
  central : CountInterval
  classes : List (String × ℚ)
  classError : ℚ
  missingness : String
  missingnessSource : String
  source : String

private def firstQuantile (threshold : ℚ) : List (Nat × ℚ) → ℚ → Option Nat
  | [], _ => none
  | (count, mass) :: rest, total =>
    let next := total + mass
    if threshold ≤ next then some count else firstQuantile threshold rest next

private def predict? (coverage : ℚ) (rows : List (String × List (String × ℚ))) (law : Process) :
    Option Prediction := do
  let mass := (List.range (law.state.individuals + 1)).map fun count =>
    (count, registeredPointMass law.state.individuals law.probability law.threshold count)
  unless (mass.map Prod.snd).sum == 1 do none
  let zero ← mass.lookup 0
  let lower ← firstQuantile ((1 - coverage) / 2) mass 0
  let upper ← firstQuantile ((1 + coverage) / 2) mass 0
  let mean := (mass.map fun (count, p) => (count : ℚ) * p).sum
  some ⟨law.id, law.state.id, law.probability, mass, 1 - zero, mean, ⟨lower, upper⟩,
    ← rows.lookup law.state.taxon, law.classError, law.missingness, law.missingnessSource, law.source⟩

inductive Recovery where
  | missing
  | recovered (interval : CountInterval) (classes : Option (List (String × ℚ)))
      (supportMass : ℚ) (classification : Option Bool)

def Recovery.compatible : Recovery → Option Bool
  | .missing => none
  | .recovered _ _ mass classification => some (0 < mass && classification.getD true)

def Recovery.acquisitionContent : Recovery → Option (CountInterval × Option (List (String × ℚ)))
  | .missing => none
  | .recovered interval classes _ _ => some (interval, classes)

@[simp] theorem Recovery.missing_no_compatibility : Recovery.missing.compatible = none := rfl

structure Regime where
  deposit : String
  laboratory : String
  instrument : String
  preservation : String
  deriving DecidableEq

structure Observation where
  id : String
  process : String
  partition : String
  dependence : String
  specimen : String
  site : String
  family : String
  regime : Regime
  source : String
  likelihood : String
  recovery : Recovery

private def observation? (bits : Nat) (classes : List String) (predictions : List Prediction) (value : Value) :
    Option Observation := do
  let fields ← observationFields? value
  let id ← text? (← field? fields "observation_id")
  let process ← text? (← field? fields "process_id")
  let prediction ← predictions.find? (fun row => row.id == process)
  let partition ← text? (← field? fields "partition")
  unless partition == "calibration" || partition == "withheld" do none
  let dependence ← text? (← field? fields "dependence")
  unless dependence == "independent-of-candidate/v1" ||
      (partition == "calibration" && dependence == "tuned-to-candidate/v1") do none
  let specimen ← text? (← field? fields "specimen_group")
  let site ← text? (← field? fields "site_group")
  let family ← text? (← field? fields "source_family")
  let regime : Regime := ⟨← text? (← field? fields "deposit"), ← text? (← field? fields "laboratory"),
    ← text? (← field? fields "instrument"), ← text? (← field? fields "preservation_regime")⟩
  let source ← digest? (← field? fields "source_digest")
  let likelihood ← digest? (← field? fields "observation_likelihood_digest")
  let recovered ← bool? (← field? fields "recovered")
  let count ← field? fields "observed_count_interval"
  let observedClasses ← field? fields "observed_class_distribution"
  let recovery ← if recovered then do
      let interval ← countInterval? count
      let mass := ((prediction.mass.filter fun (count, _) =>
        interval.lower ≤ count && count ≤ interval.upper).map Prod.snd).sum
      let checked ← classCheck? bits classes prediction.classes prediction.classError interval observedClasses
      some (.recovered interval (checked.map Prod.fst) mass (checked.map Prod.snd))
    else do
      let .null := count | none
      let .null := observedClasses | none
      some .missing
  some ⟨id, process, partition, dependence, specimen, site, family, regime, source, likelihood, recovery⟩

private def observationsAgree (a b : Observation) : Bool :=
  let sameSplit := a.partition == b.partition
  let sameSpecimen := a.process == b.process && a.family == b.family && a.site == b.site && a.regime == b.regime
  let distinctAcquisition := (a.process, a.regime, a.recovery.acquisitionContent) !=
    (b.process, b.regime, b.recovery.acquisitionContent)
  (a.specimen != b.specimen || (sameSplit && sameSpecimen)) &&
    (a.family != b.family || sameSplit) &&
    ((a.source, a.likelihood) != (b.source, b.likelihood) || sameSplit) &&
    (distinctAcquisition || sameSplit)

structure Report where
  coverage : ℚ
  predictions : List Prediction
  observations : List Observation

def Report.recoveredChecks (report : Report) : List (String × Bool) :=
  report.observations.filterMap fun row => row.recovery.compatible.map (row.id, ·)

def Report.allCompatible (report : Report) : Bool :=
  report.recoveredChecks.all Prod.snd

theorem Report.allCompatible_iff (report : Report) :
    report.allCompatible = true ↔ ∀ check ∈ report.recoveredChecks, check.2 = true := List.all_eq_true

private def compareClaims? (bits : Nat) (report : Report) (value : Value) : Option Unit := do
  let claim ← object? ["predictions", "observation_compatibility", "all_recovered_observations_compatible",
    "ecological_conclusion"] value
  literal? "not-established" (← field? claim "ecological_conclusion")
  let summaries ← object? (report.predictions.map Prediction.id) (← field? claim "predictions")
  for prediction in report.predictions do
    let fields ← object? ["occurrence_probability", "expected_registered_count", "central_count_interval"]
      (← field? summaries prediction.id)
    let occurrence ← rational? bits (← field? fields "occurrence_probability")
    let mean ← rational? bits (← field? fields "expected_registered_count")
    let central ← countInterval? (← field? fields "central_count_interval")
    unless occurrence == prediction.occurrence && mean == prediction.mean && central == prediction.central do none
  let checks ← object? (report.recoveredChecks.map Prod.fst) (← field? claim "observation_compatibility")
  for (id, compatible) in report.recoveredChecks do
    let declared ← bool? (← field? checks id)
    unless compatible == declared do none
  let aggregate ← bool? (← field? claim "all_recovered_observations_compatible")
  if aggregate == report.allCompatible then some () else none

/-- Recompute the complete finite count report. Recovered disagreements
    remain adverse results, while missing rows carry no compatibility flag. -/
def replay? (bits : Nat) (value : Value) : Option Report := do
  let fields ← documentFields? value
  let model ← object? ["identity", "source_digest", "study_sampling"] (← field? fields "model")
  let _ ← text? (← field? model "identity")
  let _ ← digest? (← field? model "source_digest")
  let sampling ← text? (← field? model "study_sampling")
  unless ["actual", "hypothetical", "synthetic"].contains sampling do none
  let originalStates ← limitedArray? 1 64 (← field? fields "latent_states")
  let states ← originalStates.mapM latentState?
  unless (states.map LatentState.id).Nodup do none
  let taxonomy ← taxonomy? (← field? fields "taxonomic_model")
  let confusion ← object? ((states.map LatentState.taxon).dedup) taxonomy.confusion
  let classes ← confusion.mapM fun (label, row) => do some (label, ← taxonomyRow? bits taxonomy.classes row)
  let originalProcesses ← limitedArray? 1 128 (← field? fields "observation_processes")
  let processes ← originalProcesses.mapM (process? bits states)
  unless (processes.map Process.id).Nodup do none
  let coverage ← probability? bits (← field? fields "prediction_coverage")
  unless 0 < coverage && coverage < 1 do none
  let predictions ← processes.mapM (predict? coverage classes)
  let originalObservations ← limitedArray? 2 256 (← field? fields "observations")
  let observations ← originalObservations.mapM (observation? bits taxonomy.classes predictions)
  unless (observations.map Observation.id).Nodup &&
    observations.all (fun row => observations.all (observationsAgree row)) do none
  let calibration := observations.filter (fun row => row.partition == "calibration")
  let withheld := observations.filter (fun row => row.partition == "withheld")
  unless calibration.any (fun row => row.recovery.compatible.isSome) &&
    withheld.any (fun row => row.recovery.compatible.isSome) &&
    withheld.any (fun row => !calibration.any (fun other => other.regime == row.regime)) do none
  let report := Report.mk coverage predictions observations
  compareClaims? bits report (← field? fields "claim")
  some report

end GeoLean.Proof.FossilObservationSource
