import GeoLean.ReservoirFormation.R01.MaturityComparison
import GeoLean.ReservoirFormation.R01.ThermalConversion
import GeoLean.ReservoirFormation.R01.ThermalRateOutward
import GeoLean.Statistics.ChronologyOriginals
import GeoLean.UQ.AffinePolygonMoments

/-! Reconstruct affine BP1950 exposure, then accumulate conditional Arrhenius
dose on the same deposition coordinate at every stage. The exact combined
forecast proof can use this replay and `MaturityComparison` on shared bytes.
Rate enclosure and completeness of maturity-fit clipping remain premises. -/
namespace GeoLean.ReservoirFormation.R01.MaturityDose

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Statistics.ChronologyOriginals (reconstructValues History Cell)
open GeoLean.UQ.AffinePolygonMoments (Point Polygon Form clip rectangle)
open GeoLean.ReservoirFormation.R01.MaturityComparison (Original Band)
open GeoLean.ReservoirFormation.R01.ThermalRate (Stage)

structure Affine where
  base : ℚ
  slope : ℚ
  deriving Repr, DecidableEq

def Affine.at (line : Affine) (y : ℚ) : ℚ := line.base + line.slope * y
def Affine.realAt (line : Affine) (y : ℝ) : ℝ := line.base + line.slope * y
def Affine.add (a b : Affine) : Affine := ⟨a.base + b.base, a.slope + b.slope⟩
def Affine.subtract (a b : Affine) : Affine := ⟨a.base - b.base, a.slope - b.slope⟩
def Affine.scale (a : ℚ) (line : Affine) : Affine := ⟨a * line.base, a * line.slope⟩

theorem elapsed_at {older younger : Affine} {y : ℝ} :
    (older.subtract younger).realAt y = older.realAt y - younger.realAt y := by
  simp [Affine.subtract, Affine.realAt, Rat.cast_sub]
  ring

theorem nonnegative_elapsed_on_support {elapsed : Affine} {left right y : ℝ}
    (atLeft : 0 ≤ elapsed.realAt left) (atRight : 0 ≤ elapsed.realAt right)
    (retained : left ≤ y ∧ y ≤ right) : 0 ≤ elapsed.realAt y := by
  simpa [Affine.realAt] using
    (GeoLean.Statistics.ChronologyAffineCells.affine_order_on_interval
      (firstBase := 0) (firstSlope := 0) (secondBase := (elapsed.base : ℝ))
      (secondSlope := (elapsed.slope : ℝ)) (by simpa [Affine.realAt] using atLeft)
      (by simpa [Affine.realAt] using atRight) retained)

structure Dose where
  lower : Affine
  upper : Affine
  deriving Repr, DecidableEq

def Dose.zero : Dose := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

def Dose.addStage (dose : Dose) (elapsed : Affine) (rate : Band) : Dose :=
  ⟨dose.lower.add (elapsed.scale rate.lower), dose.upper.add (elapsed.scale rate.upper)⟩

def Dose.contains (dose : Dose) (y total : ℝ) : Prop :=
  dose.lower.realAt y ≤ total ∧ total ≤ dose.upper.realAt y

theorem add_stage_sound {prior : Dose} {elapsed : Affine} {rate : Band} {y total k : ℝ}
    (previous : prior.contains y total) (forward : 0 ≤ elapsed.realAt y)
    (boundedRate : rate.contains k) :
    (prior.addStage elapsed rate).contains y (total + k * elapsed.realAt y) := by
  have lower : (prior.addStage elapsed rate).lower.realAt y =
      prior.lower.realAt y + (rate.lower : ℝ) * elapsed.realAt y := by
    simp [Dose.addStage, Affine.realAt, Affine.add, Affine.scale, Rat.cast_add, Rat.cast_mul]
    ring
  have upper : (prior.addStage elapsed rate).upper.realAt y =
      prior.upper.realAt y + (rate.upper : ℝ) * elapsed.realAt y := by
    simp [Dose.addStage, Affine.realAt, Affine.add, Affine.scale, Rat.cast_add, Rat.cast_mul]
    ring
  exact ⟨by rw [lower]; exact add_le_add previous.1 (mul_le_mul_of_nonneg_right boundedRate.1 forward),
    by rw [upper]; exact add_le_add previous.2 (mul_le_mul_of_nonneg_right boundedRate.2 forward)⟩

structure TimedRate where
  elapsed : Affine
  rate : Band
  deriving Repr

def accumulate (dose : Dose) (stages : List TimedRate) : Dose :=
  stages.foldl (fun previous stage => previous.addStage stage.elapsed stage.rate) dose

def observedDose (y : ℝ) (initial : ℝ) (stages : List (TimedRate × ℝ)) : ℝ :=
  stages.foldl (fun prior (stage, k) => prior + k * stage.elapsed.realAt y) initial

theorem accumulate_sound {y initial : ℝ} {dose : Dose} {stages : List (TimedRate × ℝ)}
    (start : dose.contains y initial)
    (staged : ∀ pair ∈ stages, 0 ≤ pair.1.elapsed.realAt y ∧ pair.1.rate.contains pair.2) :
    (accumulate dose (stages.map Prod.fst)).contains y (observedDose y initial stages) := by
  induction stages generalizing dose initial with
  | nil => exact start
  | cons pair rest ih =>
    have next := staged pair List.mem_cons_self
    exact ih (add_stage_sound start next.1 next.2)
      (fun stage member => staged stage (List.mem_cons_of_mem _ member))

structure Inputs where
  registration : Original
  forecast : Original
  thermalRequest : Original
  thermalModel : Original
  datedRequest : Original
  provenanceReport : Original
  dating : List Original

def Inputs.pins (inputs : Inputs) : List String :=
  [inputs.registration.digest, inputs.forecast.digest, inputs.thermalRequest.digest,
    inputs.thermalModel.digest, inputs.datedRequest.digest, inputs.provenanceReport.digest] ++
    inputs.dating.map Original.digest

structure Selected where
  pins : List String

structure Documents where
  registration : Value
  forecast : Value
  thermalRequest : Value
  thermalModel : Value
  datedRequest : Value
  provenanceReport : Value
  dating : List (String × Value)

def checkPins (selected : Selected) (inputs : Inputs) : Bool :=
  decide (inputs.pins = selected.pins ∧ selected.pins.Nodup ∧ selected.pins.all Graph.digestSyntax = true)

def readOriginal (limits : Limits) (original : Original) : Option Value :=
  decodeBytes some original.bytes limits

def matchesOriginal (limits : Limits) (original : Original) (expected : Value) : Bool :=
  match readOriginal limits original with
  | none => false
  | some decoded => Canonical.valueEq decoded expected

theorem matches_original_eq {limits : Limits} {original : Original} {expected : Value}
    (checked : matchesOriginal limits original expected = true) : readOriginal limits original = some expected := by
  unfold matchesOriginal at checked
  cases read : readOriginal limits original with
  | none => simp [read] at checked
  | some actual =>
    simp only [read] at checked
    rw [(Canonical.valueEq_iff _ _).mp checked]

def readDating (limits : Limits) : List Original → Option (List (String × Value))
  | [] => some []
  | original :: rest => do
    return (original.digest, ← readOriginal limits original) :: (← readDating limits rest)

theorem read_dating_cons {limits : Limits} {original : Original} {rest : List Original}
    {expected : Value} {later : List (String × Value)}
    (read : readOriginal limits original = some expected) (tail : readDating limits rest = some later) :
    readDating limits (original :: rest) = some ((original.digest, expected) :: later) := by
  simp [readDating, read, tail]

def readDocuments (limits : Limits) (inputs : Inputs) : Option Documents := do
  return ⟨← readOriginal limits inputs.registration, ← readOriginal limits inputs.forecast,
    ← readOriginal limits inputs.thermalRequest, ← readOriginal limits inputs.thermalModel,
    ← readOriginal limits inputs.datedRequest, ← readOriginal limits inputs.provenanceReport,
    ← readDating limits inputs.dating⟩

theorem read_documents_assembled {limits : Limits} {inputs : Inputs} {docs : Documents}
    (registration : readOriginal limits inputs.registration = some docs.registration)
    (forecast : readOriginal limits inputs.forecast = some docs.forecast)
    (thermalRequest : readOriginal limits inputs.thermalRequest = some docs.thermalRequest)
    (thermalModel : readOriginal limits inputs.thermalModel = some docs.thermalModel)
    (datedRequest : readOriginal limits inputs.datedRequest = some docs.datedRequest)
    (provenanceReport : readOriginal limits inputs.provenanceReport = some docs.provenanceReport)
    (dating : readDating limits inputs.dating = some docs.dating) :
    readDocuments limits inputs = some docs := by
  cases docs
  simp [readDocuments, registration, forecast, thermalRequest, thermalModel, datedRequest, provenanceReport, dating]

private abbrev Object := List (String × Value)

private def keyed? : Value → Option Object
  | .object fields => if (fields.map Prod.fst).Nodup then some fields else none
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def named (fields : Object) (key value : String) : Option Unit :=
  field? fields key >>= literal? value

private def asserted (fields : Object) (key : String) (expected : Bool) : Option Unit := do
  let .bool value ← field? fields key | none
  guard (value = expected)

private def same (first second : Value) : Bool :=
  Canonical.valueEq (Canonical.normalize first) (Canonical.normalize second)

private def matchValue (a b : Object) (key : String) : Option Unit := do
  guard (same (← field? a key) (← field? b key))

private def q (record : Object) (key : String) : Option ℚ :=
  field? record key >>= rational? 96

private def band? : Value → Option Band
  | .array [a, b] => do
    let lo ← rational? 14000 a
    let hi ← rational? 14000 b
    guard (0 ≤ lo ∧ lo ≤ hi)
    return ⟨lo, hi⟩
  | _ => none

private def vertex? : Value → Option Point
  | .array [x, y] => do return (← rational? 14000 x, ← rational? 14000 y)
  | _ => none

private def fitPolygon (cell : Cell) : Option Polygon := do
  let (_, xUpper) :: (_, xLower) :: (_, yUpper) :: (_, yLower) :: fitted := cell.fitRows | none
  let box := (rectangle (-xLower.upper, xUpper.upper) (-yLower.upper, yUpper.upper)).eraseDups
  return fitted.foldl (fun polygon (_, plane) =>
    clip polygon ⟨plane.upper, -plane.calibration, -plane.deposition⟩) box

private def withinDatedCell (polygon : Polygon) (cell : Cell) : Bool :=
  polygon.all fun (x, y) => cell.fitRows.all fun (_, row) =>
    decide (row.calibration * x + row.deposition * y ≤ row.upper)

private def assignCells (polygons : List Polygon) (cells : List Cell) : Bool :=
  match polygons, cells with
  | [], _ => true
  | _ :: _, [] => false
  | shape :: shapes, cell :: rest =>
    if withinDatedCell shape cell then assignCells shapes rest else assignCells polygons rest
termination_by structural cells

private def eventAge (history : History) (id : String) : Option Affine := do
  let age ← history.events.find? (fun event => event.location.name == id)
  return ⟨age.yearsBP.1, age.yearsBP.2⟩

private def exposure (history : History) (timeline : List String) : Option (List Affine) := do
  let ages ← timeline.mapM (eventAge history)
  return ages.zipWith Affine.subtract ages.tail

private def dosePrefixes (elapsed : List Affine) (rates : List Band) : List Dose :=
  ((elapsed.zip rates).scanl (fun dose (e, k) => dose.addStage e k) Dose.zero).tail

private def overVertices (dose : Dose) (shape : Polygon) : Option Band := do
  let (_, first) :: rest := shape | none
  return rest.foldl (fun e (_, y) => ⟨min e.lower (dose.lower.at y), max e.upper (dose.upper.at y)⟩)
    ⟨dose.lower.at first, dose.upper.at first⟩

private def mergeOrdered (last : Band) : List Band → List Band
  | [] => [last]
  | band :: tail =>
    if band.lower ≤ last.upper then mergeOrdered ⟨last.lower, max last.upper band.upper⟩ tail
    else last :: mergeOrdered band tail

private def insertBand (band : Band) : List Band → List Band
  | [] => [band]
  | next :: rest =>
    if band.lower ≤ next.lower then band :: next :: rest else next :: insertBand band rest

private def mergeBands (bands : List Band) : List Band :=
  match bands.foldr insertBand [] with
  | [] => []
  | head :: tail => mergeOrdered head tail

private def originalStage (frequency activation : ℚ) (older younger : String) (stage : Value) : Option Stage := do
  let fields ← object? ["older_event", "younger_event", "burial_m", "surface_K", "gradient_K_per_m"] stage
  named fields "older_event" older
  named fields "younger_event" younger
  let burial ← q fields "burial_m"
  let surface ← q fields "surface_K"
  let gradient ← q fields "gradient_K_per_m"
  guard (0 ≤ burial ∧ 0 < surface ∧ 0 ≤ gradient)
  return ⟨frequency, activation, burial, surface, gradient⟩

private def selectedRates (timeline : List String) (model output : Object) : Option (List (Stage × Band)) := do
  let frequency ← q model "frequency_per_year"
  let activation ← q model "activation_temperature_K"
  guard (0 < frequency ∧ 0 < activation)
  let .array stages ← field? model "stages" | none
  guard (stages.length + 1 = timeline.length)
  let original ← ((timeline.zip timeline.tail).zip stages).mapM fun ((older, younger), stage) =>
    originalStage frequency activation older younger stage
  let reported ← field? output "temperature_kelvin" >>= array? (rational? 14000)
  let rates ← field? output "rate_per_year" >>= array? band?
  guard (reported = original.map Stage.temperature ∧ rates.length = stages.length)
  guard (rates.all (fun rate => decide (rate.upper ≤ frequency)))
  return original.zip rates

private structure ConversionProfile where
  mass : Band
  fraction : Bool

private def conversionProfile (model report : Object) : Option ConversionProfile := do
  let originalMass ← field? model "initial_organic_potential_kg_per_tonne"
  guard (same originalMass (← field? report "initial_organic_potential_kg_per_tonne"))
  let mass ← band? originalMass
  guard (mass.upper ≤ 1000)
  let observable ← field? model "observable" >>= text?
  guard (observable ∈ ["transformed-fraction", "vitrinite-reflectance-percent"])
  return ⟨mass, observable == "transformed-fraction"⟩

private def observationOperator (profile : ConversionProfile) (model : Object) : Option ThermalConversion.Operator := do
  let law ← field? model "observation_operator" >>= object? ["intercept", "slope", "absolute_error"]
  let intercept ← q law "intercept"
  let slope ← q law "slope"
  let residual ← q law "absolute_error"
  guard (0 ≤ intercept ∧ 0 < slope ∧ 0 ≤ residual ∧ (profile.fraction = true → intercept = 0 ∧ slope = 1))
  return ⟨intercept, slope, residual, profile.fraction⟩

private def checkProjection (mass : Band) (law : ThermalConversion.Operator) (bands : List Band)
    (fields : Object) : Option Unit := do
  let projections := bands.map (ThermalConversion.project mass law)
  let quantities : List (String × (ThermalConversion.Projection → Band)) := [
    ("converted_fraction", (·.convertedFraction)), ("unconverted_fraction", (·.unconvertedFraction)),
    ("converted_potential_kg_per_tonne", (·.convertedPotential)),
    ("remaining_potential_kg_per_tonne", (·.remainingPotential)), ("observed_index", (·.observedIndex))]
  for (role, projection) in quantities do
    let reported ← field? fields role >>= array? band?
    guard (reported = mergeBands (projections.map projection))

private def bandAtEvent (conversion : Option (Band × ThermalConversion.Operator)) (dose : Dose)
    (shapes : List Polygon) (value : Value) : Option Value := do
  let fields ← keyed? value
  if shapes.isEmpty then
    guard fields.isEmpty
    return .array []
  else
    let fields ← object? ["dose", "converted_fraction", "unconverted_fraction", "converted_potential_kg_per_tonne",
      "remaining_potential_kg_per_tonne", "observed_index"] value
    let bands ← shapes.mapM (overVertices dose)
    guard (bands.all (fun band => decide (0 ≤ band.lower ∧ band.lower ≤ band.upper)))
    let reported ← field? fields "dose" >>= array? band?
    guard (reported = mergeBands bands)
    if let some (mass, law) := conversion then checkProjection mass law bands fields
    field? fields "observed_index"

private def checkScenario (conversion : Option ConversionProfile) (history : History) (timeline : List String) (checkpoint : String)
    (elapsed : List Affine) (datedShapes : List Polygon) (model : Value) (rawReport rawForecast : Value) : Option Unit := do
  let model ← object? ["id", "frequency_per_year", "activation_temperature_K", "observation_operator", "stages"] model
  let report ← object? ["temperature_kelvin", "rate_per_year", "predictions_after_fit", "heldout_measurements",
    "fit_decision", "fit_parameter_witness", "fit_outer_polygons", "joint_fit_heldout_decision",
    "joint_parameter_witness", "joint_outer_polygons"] rawReport
  let forecast ← object? ["fit_decision", "prediction"] rawForecast
  let heldout ← field? report "heldout_measurements" >>= keyed?
  guard heldout.isEmpty
  let conversion ← conversion.mapM (fun profile => return (profile.mass, ← observationOperator profile model))
  let rates ← selectedRates timeline model report
  let shapes ← field? report "fit_outer_polygons" >>= array? (array? vertex?)
  guard (shapes.all fun poly => !poly.isEmpty && poly.length ≤ 260)
  guard (assignCells shapes history.cells)
  let fit ← field? report "fit_decision" >>= text?
  if datedShapes.isEmpty then
    guard (fit = "NO_DATED_CHRONOLOGY" ∧ shapes.isEmpty)
  else if fit = "DISCONFIRMED" then
    guard shapes.isEmpty
  else
    guard (fit ∈ ["NO_MEASUREMENTS", "UNRESOLVED", "WITNESSED_COMPATIBLE"])
    guard (!shapes.isEmpty)
  named forecast "fit_decision" fit
  let events := timeline.tail
  let estimates ← field? report "predictions_after_fit" >>= object? events
  let projected ← (events.zip (dosePrefixes elapsed (rates.map Prod.snd))).mapM fun (event, dose) => do
    return (event, ← bandAtEvent conversion dose shapes (← field? estimates event))
  guard (same (← projected.lookup checkpoint) (← field? forecast "prediction"))

private def checkHistory (conversion : Option ConversionProfile) (history : History) (timeline : List String) (checkpoint : String)
    (models : Object) (report forecast : Value) : Option Unit := do
  let elapsed ← exposure history timeline
  let datedShapes := (← history.cells.mapM fitPolygon).filter (fun polygon => !polygon.isEmpty)
  guard (elapsed.all fun stage => datedShapes.all fun polygon =>
    polygon.all fun (_, y) => decide (0 ≤ stage.at y))
  let ids := models.map Prod.fst
  let cases ← object? ids report
  let predictions ← object? ids forecast
  for (id, model) in models do
    checkScenario conversion history timeline checkpoint elapsed datedShapes model (← cases.lookup id) (← predictions.lookup id)

private def keyInputs (registration forecast request model report : Object) (inputs : Inputs) : Option (List String) := do
  named registration "format" "scicert-reservoir-r01-maturity-registration/2"
  named registration "thermal_request_sha256" inputs.thermalRequest.digest
  named forecast "format" "scicert-reservoir-r01-fit-only-maturity-forecast/1"
  named forecast "registration_sha256" inputs.registration.digest
  named forecast "thermal_request_sha256" inputs.thermalRequest.digest
  for key in ["formation", "checkpoint", "target", "issued_at_s"] do matchValue registration forecast key
  named request "format" "scicert-basin-thermal-history-request/1"
  named request "chronology" inputs.datedRequest.digest
  named request "model" inputs.thermalModel.digest
  named model "format" "scicert-source-rock-thermal-histories/1"
  named model "law" "first-order-Arrhenius/equilibrium-geothermal-gradient/1"
  named model "initial_unconverted_fraction" "1/1"
  named report "format" "scicert-basin-thermal-history-result/1"
  named report "status" "OPEN"
  named report "qualification_status" "NOT_QUALIFIED"
  named report "burial_chronology_support" "fit-dated-controls-only"
  named report "request_sha256" inputs.thermalRequest.digest
  named report "chronology" inputs.datedRequest.digest
  named report "model" inputs.thermalModel.digest
  for data in [request, model, report] do matchValue registration data "formation"
  matchValue request report "request_id"
  matchValue model report "observable"
  let target ← field? registration "target" >>= keyed?
  matchValue target model "observable"
  guard (same (← field? target "method") (← field? model "observation_method"))
  let roster ← field? registration "fit_originals" >>= array? text?
  let used ← field? report "source_digests" >>= array? text?
  guard (roster.Nodup ∧ List.Perm used roster ∧
    ([inputs.thermalModel.digest, inputs.datedRequest.digest] ++ inputs.dating.map Original.digest).all roster.contains)
  for key in ["physical_law_calibration_established", "native_kernel_checked", "charge_migration_established",
      "organic_facies_deposition_established", "source_rock_presence_established", "trap_seal_preservation_established",
      "reservoir_presence_established", "production_established", "heldout_families_disjoint"] do
    asserted report key false
  let sequence ← field? request "checkpoints_oldest_first"
  guard (same sequence (← field? report "timeline_events"))
  let timeline ← array? text? sequence
  guard (2 ≤ timeline.length ∧ timeline.length ≤ 25 ∧ timeline.Nodup)
  return timeline

/-- Replay the paired dose recurrence and the complete reported dose unions
on checked wire values. The original-byte entry point obtains these values
from precisely the same pinned receipts. -/
private def replayProfile (withConversion : Bool) (inputs : Inputs) (docs : Documents) : Option Unit := do
  let registration ← object? ["format", "formation", "checkpoint", "target", "issued_at_s",
    "maximum_absolute_error", "thermal_request_sha256", "fit_originals", "fit_exposure"] docs.registration
  let forecast ← object? ["format", "registration_sha256", "thermal_request_sha256", "formation",
    "checkpoint", "target", "issued_at_s", "scenarios"] docs.forecast
  let request ← object? ["format", "request_id", "formation", "chronology", "checkpoints_oldest_first",
    "model", "observations"] docs.thermalRequest
  let model ← object? ["format", "law", "formation", "initial_unconverted_fraction", "observable",
    "observation_method", "initial_organic_potential_kg_per_tonne", "histories"] docs.thermalModel
  let report ← object? ["format", "status", "resolution", "request_id", "request_sha256", "formation",
    "chronology", "chronology_resolution", "burial_chronology_support", "timeline_events", "model", "source_digests",
    "scenarios", "observable", "observations", "shared_fit_or_tuned_heldout_families", "heldout_families_disjoint",
    "numerics", "initial_organic_potential_kg_per_tonne", "physical_law_calibration_established", "native_kernel_checked",
    "charge_migration_established", "organic_facies_deposition_established", "source_rock_presence_established",
    "trap_seal_preservation_established", "reservoir_presence_established", "production_established", "qualification_status"]
    docs.provenanceReport
  let timeline ← keyInputs registration forecast request model report inputs
  let conversion ← if withConversion then some <$> conversionProfile model report else pure none
  let checkpoint ← field? registration "checkpoint" >>= text?
  guard (timeline.tail.contains checkpoint)
  let .array histories ← field? model "histories" | none
  guard (0 < histories.length ∧ histories.length ≤ 16)
  let models ← histories.mapM fun original => do
    let fields ← keyed? original
    return (← field? fields "id" >>= text?, original)
  guard (models.map Prod.fst).Nodup
  let dated ← object? ["format", "request_id", "model", "calibration", "controls", "events", "contrasts"] docs.datedRequest
  let .array controls ← field? dated "controls" | none
  for control in controls do
    let fields ← object? ["id", "source", "role"] control
    let role ← field? fields "role" >>= text?
    guard (role = "fit" ∨ role = "tuned")
  let reconstructed ← reconstructValues docs.datedRequest docs.dating [] none
  let names := reconstructed.histories.map History.name
  let outputs ← field? report "scenarios" >>= object? names
  let published ← field? forecast "scenarios" >>= object? names
  for history in reconstructed.histories do
    checkHistory conversion history timeline checkpoint models (← outputs.lookup history.name) (← published.lookup history.name)

def replayDecoded (inputs : Inputs) (docs : Documents) : Option Unit := replayProfile false inputs docs

def replayConversionDecoded (inputs : Inputs) (docs : Documents) : Option Unit := replayProfile true inputs docs

/-- The digest inventory is selected by the host. The kernel proof of this
entry point can compose separate original decoding and dose checks. -/
def replay (selected : Selected) (inputs : Inputs) (limits : Limits) : Option Unit := do
  guard (checkPins selected inputs)
  replayDecoded inputs (← readDocuments limits inputs)

theorem replay_from_decoded {selected : Selected} {inputs : Inputs} {limits : Limits} {docs : Documents}
    {result : Option Unit}
    (pins : checkPins selected inputs = true) (decoded : readDocuments limits inputs = some docs)
    (recurrence : replayDecoded inputs docs = result) : replay selected inputs limits = result := by
  simp [replay, pins, decoded, recurrence]

/-- Verify the same original dose recurrence and all subsequent projected pools. -/
def replayWithConversion (selected : Selected) (inputs : Inputs) (limits : Limits) : Option Unit := do
  guard (checkPins selected inputs)
  replayConversionDecoded inputs (← readDocuments limits inputs)

theorem replay_conversion_from_decoded {selected : Selected} {inputs : Inputs} {limits : Limits} {docs : Documents}
    {result : Option Unit}
    (pins : checkPins selected inputs = true) (decoded : readDocuments limits inputs = some docs)
    (projected : replayConversionDecoded inputs docs = result) : replayWithConversion selected inputs limits = result := by
  simp [replayWithConversion, pins, decoded, projected]

def originalRateRoster (docs : Documents) : Option (List (Stage × Band)) := do
  let request ← keyed? docs.thermalRequest
  let timeline ← field? request "checkpoints_oldest_first" >>= array? text?
  let model ← keyed? docs.thermalModel
  let .array histories ← field? model "histories" | none
  let models ← histories.mapM fun original => do
    let fields ← object? ["id", "frequency_per_year", "activation_temperature_K", "observation_operator", "stages"] original
    return (← field? fields "id" >>= text?, fields)
  let report ← keyed? docs.provenanceReport
  let dated ← field? report "scenarios" >>= keyed?
  guard (!dated.isEmpty && !models.isEmpty)
  let stages ← dated.mapM fun (_, original) => do
    let scenarios ← object? (models.map Prod.fst) original
    models.mapM fun (id, input) => do
      let output ← scenarios.lookup id >>= keyed?
      selectedRates timeline input output
  return stages.flatten.flatten

private def stageRateAdmitted (entry : Stage × Band) : Bool :=
  ThermalRateOutward.checkRate entry.1 (entry.2.lower, entry.2.upper)

/-- Add the outward Arrhenius check to the already selected dose roster. -/
def checkRateEnclosures (docs : Documents) : Option Unit := do
  let roster ← originalRateRoster docs
  guard (roster.all stageRateAdmitted)

theorem original_rate_roster_sound {docs : Documents} {roster : List (Stage × Band)} {entry : Stage × Band}
    (selected : originalRateRoster docs = some roster) (checked : checkRateEnclosures docs = some ())
    (member : entry ∈ roster) :
    ThermalRateOutward.encloses (entry.2.lower, entry.2.upper) entry.1.rate := by
  have all : roster.all stageRateAdmitted = true := by
    simpa [checkRateEnclosures, selected] using checked
  exact ThermalRateOutward.checked_rate_sound (List.all_eq_true.mp all _ member)

/-- The original bytes verify the dose recurrence and its stage-rate premise. -/
def replayWithRates (selected : Selected) (inputs : Inputs) (limits : Limits) : Option Unit := do
  guard (checkPins selected inputs)
  let docs ← readDocuments limits inputs
  replayDecoded inputs docs
  checkRateEnclosures docs

theorem replay_rates_from_decoded {selected : Selected} {inputs : Inputs} {limits : Limits} {docs : Documents}
    {result : Option Unit}
    (pins : checkPins selected inputs = true) (decoded : readDocuments limits inputs = some docs)
    (recurrence : replayDecoded inputs docs = some ()) (rates : checkRateEnclosures docs = result) :
    replayWithRates selected inputs limits = result := by
  simp [replayWithRates, pins, decoded, recurrence, rates]

theorem replay_rate_evidence {selected : Selected} {inputs : Inputs} {limits : Limits}
    (accepted : replayWithRates selected inputs limits = some ()) :
    ∃ docs roster, readDocuments limits inputs = some docs ∧ originalRateRoster docs = some roster ∧
      ∀ entry ∈ roster, ThermalRateOutward.encloses (entry.2.lower, entry.2.upper) entry.1.rate := by
  change ((guard (checkPins selected inputs = true) : Option Unit).bind (fun _ =>
    (readDocuments limits inputs).bind (fun docs =>
      (replayDecoded inputs docs).bind (fun _ => checkRateEnclosures docs)))) = some () at accepted
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨docs, decoded, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, rates⟩ := Option.bind_eq_some_iff.mp rest
  have stages := rates
  change (originalRateRoster docs).bind (fun entries => guard (entries.all stageRateAdmitted = true)) = some () at stages
  obtain ⟨roster, selectedRates, _⟩ := Option.bind_eq_some_iff.mp stages
  exact ⟨docs, roster, decoded, selectedRates, fun _ member => original_rate_roster_sound selectedRates rates member⟩

#print axioms elapsed_at
#print axioms nonnegative_elapsed_on_support
#print axioms add_stage_sound
#print axioms accumulate_sound
#print axioms matches_original_eq
#print axioms replay_from_decoded
#print axioms replay_conversion_from_decoded
#print axioms replay_rates_from_decoded
#print axioms original_rate_roster_sound
#print axioms replay_rate_evidence

end GeoLean.ReservoirFormation.R01.MaturityDose
