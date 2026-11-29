import GeoLean.RiverFormation.R03.RegistrationCovariance
import GeoLean.RiverFormation.R03.RouteOriginals

/-! Fit-only survey registration and the calibrated R03 route report. -/
namespace GeoLean.RiverFormation.R03.SurveyCalibrationOriginals

open GeoLean.Wire GeoLean.Wire.Fields
open RouteOriginals RegistrationCovariance
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

structure CalibrationDocuments where
  selection : Original
  beforeRegistration : Original
  afterRegistration : Original
  joint : Original
  restrictedInputs : List String

def CalibrationDocuments.all (originals : CalibrationDocuments) : List Original :=
  [originals.selection, originals.beforeRegistration, originals.afterRegistration, originals.joint]

def CalibrationDocuments.pins (originals : CalibrationDocuments) : List String :=
  originals.all.map Original.measuredDigest

structure Documents where
  route : RouteOriginals.Documents
  calibration : CalibrationDocuments

structure Registration where
  campaign : String
  available : ℚ

structure Calibration where
  context : BaselineContext
  before : Registration
  after : Registration
  jointAvailable : ℚ
  joint : Joint
  distinctCampaigns : before.campaign ≠ after.campaign
  beforeTimely : before.available ≤ jointAvailable
  afterTimely : after.available ≤ jointAvailable
  jointTimely : jointAvailable < context.issue

structure CalibrationReport where
  scope : Scope
  chart : String
  selection : String
  beforeRegistration : String
  afterRegistration : String
  jointCovariance : String
  beforeCampaign : String
  afterCampaign : String
  contrast : List (List ℚ)
  deriving DecidableEq

structure Report where
  route : RouteOriginals.Report
  calibration : CalibrationReport
  deriving DecidableEq

structure Prepared where
  route : RouteOriginals.Prepared
  calibration : Calibration
  commonScope : calibration.context.scope = route.scope
  commonIssue : calibration.context.issue = route.comparison.forecast.issued

private def pinsKeys := ["before_registration_sha256", "after_registration_sha256", "joint_covariance_sha256"]
private def coordinateOrder := ["before_east", "before_north", "after_east", "after_north"]

private def boundRegistrations (originals : CalibrationDocuments) (fields : List (String × Value)) : Option Unit := do
  exact fields "before_registration_sha256" originals.beforeRegistration.measuredDigest
  exact fields "after_registration_sha256" originals.afterRegistration.measuredDigest

private def selection? (documents : Documents) (baseline : BaselineContext) (value : Value) : Option Unit := do
  let originals := documents.calibration
  let blocked := [documents.route.request.measuredDigest, documents.route.forecast.measuredDigest,
    documents.route.before.measuredDigest, documents.route.after.measuredDigest, baseline.before.survey,
    documents.route.chart.measuredDigest] ++ originals.restrictedInputs
  require (originals.pins.all (fun pin => decide (pin ∉ blocked)) = true)
  let fields ← object? (["format", "chart_sha256"] ++ pinsKeys) value
  exact fields "format" "scicert-river-r03-survey-calibration-selection/1"
  exact fields "chart_sha256" documents.route.chart.measuredDigest
  boundRegistrations originals fields
  exact fields "joint_covariance_sha256" originals.joint.measuredDigest
  require (originals.beforeRegistration.measuredDigest = baseline.before.registration)

private def registration? (bits : ℕ) (chartDigest : String) (scope : Scope) (side : String) (issue : ℚ)
    (value : Value) : Option Registration := do
  let fields ← object? ["format", "chart_sha256", "role", "scope", "campaign", "operator", "available_s"] value
  exact fields "format" "scicert-river-r03-survey-registration/1"
  exact fields "chart_sha256" chartDigest
  exact fields "role" side
  exact fields "operator" "horizontal-translation-to-registered-chart"
  let receivedScope ← field? fields "scope" >>= object? scopeKeys >>= scope?
  let campaign ← field? fields "campaign" >>= label?
  let available ← field? fields "available_s" >>= rational? bits
  require (receivedScope = scope ∧ available < issue)
  return ⟨campaign, available⟩

private def order? (value : Value) : Option Unit := do
  let order ← array? label? value
  require (order = coordinateOrder)

private def joint? (bits : ℕ) (documents : Documents) (baseline : BaselineContext)
    (before after : Registration) (value : Value) : Option Calibration := do
  let fields ← object? ["format", "chart_sha256", "before_registration_sha256", "after_registration_sha256",
    "available_s", "order", "unit", "covariance"] value
  exact fields "format" "scicert-river-r03-survey-registration-joint-covariance/1"
  exact fields "chart_sha256" documents.route.chart.measuredDigest
  boundRegistrations documents.calibration fields
  exact fields "unit" "m2"
  field? fields "order" >>= order?
  let available ← field? fields "available_s" >>= rational? bits
  let matrix ← field? fields "covariance" >>= array? (array? (rational? bits))
  if ordered : before.campaign ≠ after.campaign ∧ before.available ≤ available ∧ after.available ≤ available ∧
      available < baseline.issue then do
    let joint ← checkJoint matrix
    return ⟨baseline, before, after, available, joint, ordered.1, ordered.2.1, ordered.2.2.1, ordered.2.2.2⟩
  else none

private def selectCalibration (documents : Documents) (limits : RouteOriginals.Limits) (context : BaselineContext) : Option Calibration :=
  (require (context.dated = true ∧ context.availability ≤ context.issue)).bind fun _ =>
  let originals := documents.calibration
  let bits := min 128 limits.timeBits
  let registration := registration? bits documents.route.chart.measuredDigest context.scope
  (decodeBytes (selection? documents context) originals.selection.bytes limits.wire).bind fun _ =>
  (decodeBytes (registration "before" context.issue) originals.beforeRegistration.bytes limits.wire).bind fun before =>
  (decodeBytes (registration "after" context.issue) originals.afterRegistration.bytes limits.wire).bind fun after =>
  decodeBytes (joint? bits documents context before after) originals.joint.bytes limits.wire

def reopen (documents : Documents) (limits : RouteOriginals.Limits) : Option Prepared :=
  let calibration := documents.calibration
  let supplemental := calibration.all.filter (fun original => decide (original.measuredDigest ∉ documents.route.pins))
  (require ((documents.route.all.map (·.bytes.length)).sum + (supplemental.map (·.bytes.length)).sum ≤ limits.wire.bytes)).bind fun _ =>
  (RouteOriginals.reopenWith documents.route limits (selectCalibration documents limits) Prod.mk).bind fun prepared =>
  let (route, checked) := prepared
  (require (route.beforePins.registration = calibration.beforeRegistration.measuredDigest ∧
    route.afterPins.registration = calibration.afterRegistration.measuredDigest ∧ route.afterPins.survey ∉ calibration.pins)).bind fun _ =>
  (require (calibration.all.all (fun original =>
    match documents.route.original? original.measuredDigest with
    | none => true
    | some shared => decide (original.bytes = shared.bytes)) = true)).bind fun _ =>
  if aligned : checked.context.scope = route.scope ∧ checked.context.issue = route.comparison.forecast.issued then
    some ⟨route, checked, aligned.1, aligned.2⟩
  else none

private theorem reopen_calibration {documents limits prepared} (accepted : reopen documents limits = some prepared) :
    ∃ context, selectCalibration documents limits context = some prepared.calibration := by
  simp only [reopen, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, ⟨route, calibration⟩, opened, _, _, _, _, result⟩ := accepted
  have exactCalibration : calibration = prepared.calibration := by
    split at result
    · exact congrArg Prepared.calibration (Option.some.inj result)
    · contradiction
  rw [← exactCalibration]
  exact RouteOriginals.reopenWith_gate opened

def Calibration.result (calibration : Calibration) (documents : Documents) : CalibrationReport :=
  ⟨calibration.context.scope, documents.route.chart.measuredDigest, documents.calibration.selection.measuredDigest,
    documents.calibration.beforeRegistration.measuredDigest, documents.calibration.afterRegistration.measuredDigest,
    documents.calibration.joint.measuredDigest, calibration.before.campaign, calibration.after.campaign,
    calibration.joint.contrastRows⟩

def Prepared.result (prepared : Prepared) (documents : Documents) : Report :=
  ⟨prepared.route.result, prepared.calibration.result documents⟩

private def parsedCalibration? (value : Value) : Option CalibrationReport := do
  let fields ← object? ["format", "scope", "chart_sha256", "selection_sha256", "originals", "campaigns", "joint_order",
    "unit", "after_minus_before_east_north_covariance", "empirical_calibration_validated",
    "independent_field_reference_established"] value
  exact fields "format" "scicert-river-r03-survey-registration-covariance/1"
  exact fields "unit" "m2"
  field? fields "joint_order" >>= order?
  require (field? fields "empirical_calibration_validated" = some (.bool false) ∧
    field? fields "independent_field_reference_established" = some (.bool false))
  let scope ← field? fields "scope" >>= object? scopeKeys >>= scope?
  let chart ← field? fields "chart_sha256" >>= digest?
  let selection ← field? fields "selection_sha256" >>= digest?
  let pins ← field? fields "originals" >>= object? pinsKeys
  let campaigns ← field? fields "campaigns" >>= object? ["before", "after"]
  let contrast ← field? fields "after_minus_before_east_north_covariance" >>= array? (array? (rational? 262144))
  return ⟨scope, chart, selection, ← field? pins "before_registration_sha256" >>= digest?,
    ← field? pins "after_registration_sha256" >>= digest?, ← field? pins "joint_covariance_sha256" >>= digest?,
    ← field? campaigns "before" >>= label?, ← field? campaigns "after" >>= label?, contrast⟩

private def report? (documents : Documents) (prepared : Prepared) (limits : RouteOriginals.Limits) (value : Value) : Option Report := do
  let (route, some calibration) ← readReport? documents.route prepared.route limits.timeBits true value | none
  return ⟨route, ← parsedCalibration? calibration⟩

structure Checked (routePins calibrationPins : List String) (documents : Documents) (limits : RouteOriginals.Limits) where
  prepared : Prepared
  report : Report
  routeExact : documents.route.pins = routePins
  calibrationExact : documents.calibration.pins = calibrationPins
  inputsExact : reopen documents limits = some prepared
  reportExact : decodeBytes (report? documents prepared limits) documents.route.report.bytes limits.wire = some report
  calculationExact : prepared.result documents = report

def check (routePins calibrationPins : List String) (documents : Documents) (limits : RouteOriginals.Limits) :
    Except Failure (Checked routePins calibrationPins documents limits) :=
  if routeExact : documents.route.pins = routePins then
    if calibrationExact : documents.calibration.pins = calibrationPins then
      if routePins.Nodup ∧ calibrationPins.Nodup ∧ (routePins ++ calibrationPins).all Graph.digestSyntax = true then
        match inputExact : reopen documents limits with
        | none => .error .inputsRejected
        | some prepared =>
          match reportExact : decodeBytes (report? documents prepared limits) documents.route.report.bytes limits.wire with
          | none => .error .reportRejected
          | some report =>
            if calculationExact : prepared.result documents = report then
              .ok ⟨prepared, report, routeExact, calibrationExact, inputExact, reportExact, calculationExact⟩
            else .error .calculationMismatch
      else .error .originalMismatch
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.reportByteMeaning {routePins calibrationPins documents limits}
    (checked : Checked routePins calibrationPins documents limits) :
    ∃ value, Grammar.ByteDocument documents.route.report.bytes value ∧
      Grammar.Admissible limits.wire documents.route.report.bytes value ∧
      report? documents checked.prepared limits value = some checked.report :=
  decodeBytes_sound checked.reportExact

theorem Checked.calibrationInputByteMeaning {routePins calibrationPins documents limits}
    (checked : Checked routePins calibrationPins documents limits) :
    ∀ original ∈ documents.calibration.all,
      ∃ value, Grammar.ByteDocument original.bytes value ∧ Grammar.Admissible limits.wire original.bytes value := by
  obtain ⟨context, opened⟩ := reopen_calibration checked.inputsExact
  simp only [selectCalibration, Option.bind_eq_some_iff] at opened
  obtain ⟨_, _, _, selection, before, registeredBefore, after, registeredAfter, joint⟩ := opened
  obtain ⟨selectionValue, selectionBytes, selectionLimits, _⟩ := decodeBytes_sound selection
  obtain ⟨beforeValue, beforeBytes, beforeLimits, _⟩ := decodeBytes_sound registeredBefore
  obtain ⟨afterValue, afterBytes, afterLimits, _⟩ := decodeBytes_sound registeredAfter
  obtain ⟨jointValue, jointBytes, jointLimits, _⟩ := decodeBytes_sound joint
  intro original member
  simp only [CalibrationDocuments.all, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨selectionValue, selectionBytes, selectionLimits⟩
  · exact ⟨beforeValue, beforeBytes, beforeLimits⟩
  · exact ⟨afterValue, afterBytes, afterLimits⟩
  · exact ⟨jointValue, jointBytes, jointLimits⟩

theorem Checked.calibrationChronology {routePins calibrationPins documents limits}
    (checked : Checked routePins calibrationPins documents limits) :
    let calibration := checked.prepared.calibration
    calibration.before.campaign ≠ calibration.after.campaign ∧
    calibration.before.available ≤ calibration.jointAvailable ∧ calibration.after.available ≤ calibration.jointAvailable ∧
    calibration.jointAvailable < checked.report.route.forecast.issue := by
  rw [← checked.calculationExact]
  simp only [Prepared.result, RouteOriginals.Prepared.result]
  rw [← checked.prepared.commonIssue]
  exact ⟨checked.prepared.calibration.distinctCampaigns, checked.prepared.calibration.beforeTimely,
    checked.prepared.calibration.afterTimely, checked.prepared.calibration.jointTimely⟩

theorem Checked.reportedContrast {routePins calibrationPins documents limits}
    (checked : Checked routePins calibrationPins documents limits) :
    checked.report.calibration.contrast = checked.prepared.calibration.joint.contrastRows := by
  rw [← checked.calculationExact]
  rfl

theorem Checked.reportedCovariance {routePins calibrationPins documents limits}
    (checked : Checked routePins calibrationPins documents limits)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (errors : Fin 4 → Ω → ℝ) (integrable : ∀ coordinate, MemLp (errors coordinate) 2 μ)
    (realizes : ∀ i j, cov[errors i, errors j; μ] = (checked.prepared.calibration.joint.entry i j : ℝ))
    (i j : Fin 2) :
    cov[errors (after i) - errors (before i), errors (after j) - errors (before j); μ] =
      (GeoLean.Validation.QuantitativeValidationSource.matrixEntry checked.report.calibration.contrast i.val j.val : ℝ) := by
  rw [checked.reportedContrast, Joint.contrastRows_entry]
  exact checked.prepared.calibration.joint.contrast_covariance errors integrable realizes i j

theorem Checked.reportedRoute {routePins calibrationPins documents limits}
    (checked : Checked routePins calibrationPins documents limits) : checked.report.route = checked.prepared.route.result := by
  rw [← checked.calculationExact]
  rfl

end GeoLean.RiverFormation.R03.SurveyCalibrationOriginals
