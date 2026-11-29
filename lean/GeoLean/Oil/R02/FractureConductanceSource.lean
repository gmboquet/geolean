import GeoLean.Oil.R02.FractureConductance
import GeoLean.Scientific.Measures
import GeoLean.Wire.Fields

/-! Exact original-byte projection for the Oil R02 smooth-segment request.
The host supplies the approved digests for the selected registration and original
roles. The certificate checks original JSON semantics and does not authenticate
signatures, instruments, hydraulic premises, or an independent reference run. -/
namespace GeoLean.Oil.R02.FractureConductanceSource

open GeoLean.Oil.R02.FractureConductance
open GeoLean.Wire GeoLean.Wire.Fields

structure Scope where
  fracture : String
  segment : String
  frame : String
  epoch : String
  datum : String
  fromPort : String
  toPort : String
  openingSupport : String
  flowSupport : String
  phase : String
  deriving DecidableEq

structure Stages (α : Type) where
  reference : α
  changed : α
  deriving DecidableEq

inductive Plateau where
  | reference
  | changed

def Stages.atPlateau (stages : Stages α) : Plateau → α
  | .reference => stages.reference
  | .changed => stages.changed

structure Pins where
  model : String
  calibration : String
  trace : String
  deriving DecidableEq

structure Selection where
  registration : String
  originals : Pins

structure Registration where
  scope : Scope
  windows : Stages Band
  geometry : Geometry
  tolerance : ℚ
  originals : Pins
  deriving DecidableEq

structure Trace where
  scope : Scope
  windows : Stages Band
  stages : Stages Stage
  deriving DecidableEq

structure Result where
  registration : String
  originals : Pins
  scope : Scope
  windows : Stages Band
  stages : Stages StageResult
  decision : Decision
  deriving DecidableEq

private def modelLaw : String := "FIXED_HORIZONTAL_SMOOTH_PARALLEL_PLATE_SINGLE_PHASE"

def wireLimits : Limits := { bytes := 1048576, depth := 16, nodes := 6400 }

private def asciiAlphaNum (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

private def identifier? : Value → Option String
  | .string text => do
    let head :: tail := text.toList | none
    guard (asciiAlphaNum head && tail.length < 128
      && tail.all (fun c => asciiAlphaNum c || ['_', '.', ':', '/', '-'].contains c))
    return text
  | _ => none

private def digest? : Value → Option String
  | .string text => do
    guard (GeoLean.Scientific.Measures.digestSyntax text)
    return text
  | _ => none

private def scope? (value : Value) : Option Scope := do
  let fields ← object? ["fracture_id", "segment_id", "frame_id", "time_epoch", "pressure_datum_id",
    "from_port_id", "to_port_id", "displacement_support_id", "flow_support_id", "fluid_phase_id"] value
  return ⟨← identifier? (← field? fields "fracture_id"), ← identifier? (← field? fields "segment_id"),
    ← identifier? (← field? fields "frame_id"), ← identifier? (← field? fields "time_epoch"),
    ← identifier? (← field? fields "pressure_datum_id"), ← identifier? (← field? fields "from_port_id"),
    ← identifier? (← field? fields "to_port_id"), ← identifier? (← field? fields "displacement_support_id"),
    ← identifier? (← field? fields "flow_support_id"), ← identifier? (← field? fields "fluid_phase_id")⟩

private def band? (bits : Nat) : Value → Option Band
  | .array [lower, upper] => do
    let lo ← rational? bits lower
    let hi ← rational? bits upper
    guard (lo ≤ hi)
    return ⟨lo, hi⟩
  | _ => none

private def stages? (entry : Value → Option α) (value : Value) : Option (Stages α) := do
  let fields ← object? ["reference", "changed"] value
  return ⟨← entry (← field? fields "reference"), ← entry (← field? fields "changed")⟩

private def pins? (value : Value) : Option Pins := do
  let fields ← object? ["constitutive_model", "observation_calibration", "trace"] value
  return ⟨← digest? (← field? fields "constitutive_model"), ← digest? (← field? fields "observation_calibration"),
    ← digest? (← field? fields "trace")⟩

private def geometry? (value : Value) : Option Geometry := do
  let fields ← object? ["reference_aperture_m", "width_m", "length_m", "dynamic_viscosity_pa_s"] value
  return ⟨← band? 256 (← field? fields "reference_aperture_m"), ← band? 256 (← field? fields "width_m"),
    ← band? 256 (← field? fields "length_m"), ← band? 256 (← field? fields "dynamic_viscosity_pa_s")⟩

def decodeRegistration (value : Value) : Option Registration := do
  let fields ← object? ["format", "law", "scope", "stage_windows_s", "geometry", "tolerance_m3_s", "originals"] value
  literal? "scicert-oil-r02-fracture-conductance-registration/1" (← field? fields "format")
  literal? modelLaw (← field? fields "law")
  return ⟨← scope? (← field? fields "scope"), ← stages? (band? 256) (← field? fields "stage_windows_s"),
    ← geometry? (← field? fields "geometry"), ← rational? 256 (← field? fields "tolerance_m3_s"),
    ← pins? (← field? fields "originals")⟩

private def stage? (value : Value) : Option Stage := do
  let fields ← object? ["pressure_from_pa", "pressure_to_pa", "normal_opening_m", "reported_flow_m3_s"] value
  return ⟨← band? 256 (← field? fields "pressure_from_pa"), ← band? 256 (← field? fields "pressure_to_pa"),
    ← band? 256 (← field? fields "normal_opening_m"), ← band? 256 (← field? fields "reported_flow_m3_s")⟩

def decodeTrace (value : Value) : Option Trace := do
  let fields ← object? ["format", "scope", "stage_windows_s", "stages"] value
  literal? "scicert-oil-r02-fracture-conductance-trace/1" (← field? fields "format")
  return ⟨← scope? (← field? fields "scope"), ← stages? (band? 256) (← field? fields "stage_windows_s"),
    ← stages? stage? (← field? fields "stages")⟩

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OUTSIDE_TOLERANCE" => some .outside
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def stageResult? (value : Value) : Option StageResult := do
  let fields ← object? ["aperture_m", "pressure_drop_pa", "conductance_m3_per_pa_s", "expected_flow_m3_s",
    "reported_flow_m3_s", "flow_residual_m3_s", "absolute_flow_residual_upper_m3_s", "flow_tolerance_m3_s",
    "decision"] value
  return ⟨← band? 8192 (← field? fields "aperture_m"), ← band? 8192 (← field? fields "pressure_drop_pa"),
    ← band? 8192 (← field? fields "conductance_m3_per_pa_s"), ← band? 8192 (← field? fields "expected_flow_m3_s"),
    ← band? 8192 (← field? fields "reported_flow_m3_s"), ← band? 8192 (← field? fields "flow_residual_m3_s"),
    ← rational? 8192 (← field? fields "absolute_flow_residual_upper_m3_s"),
    ← rational? 256 (← field? fields "flow_tolerance_m3_s"), ← decision? (← field? fields "decision")⟩

def decodeResult (value : Value) : Option Result := do
  let fields ← object? ["format", "registration_sha256", "originals", "scope", "stage_windows_s", "law", "stages",
    "decision", "native_kernel_checked", "physical_qualification_established"] value
  literal? "scicert-oil-r02-fracture-conductance-result/1" (← field? fields "format")
  literal? modelLaw (← field? fields "law")
  let .bool false ← field? fields "native_kernel_checked" | none
  let .bool false ← field? fields "physical_qualification_established" | none
  return ⟨← digest? (← field? fields "registration_sha256"), ← pins? (← field? fields "originals"),
    ← scope? (← field? fields "scope"), ← stages? (band? 256) (← field? fields "stage_windows_s"),
    ← stages? stageResult? (← field? fields "stages"), ← decision? (← field? fields "decision")⟩

def project (selection : Selection) (registration : Registration) (trace : Trace) : Result :=
  let reference := projectStage registration.geometry registration.tolerance trace.stages.reference
  let changed := projectStage registration.geometry registration.tolerance trace.stages.changed
  ⟨selection.registration, selection.originals, registration.scope, registration.windows, ⟨reference, changed⟩,
    combineDecisions reference.decision changed.decision⟩

def Admitted (selection : Selection) (registration : Registration) (trace : Trace) : Prop :=
  registration.originals = selection.originals ∧
  [selection.registration, selection.originals.model, selection.originals.calibration, selection.originals.trace].Nodup ∧
  trace.scope = registration.scope ∧ trace.windows = registration.windows ∧
  registration.scope.fromPort ≠ registration.scope.toPort ∧
  registration.windows.reference.lower < registration.windows.reference.upper ∧
  registration.windows.reference.upper ≤ registration.windows.changed.lower ∧
  registration.windows.changed.lower < registration.windows.changed.upper ∧
  registration.geometry.Positive ∧ 0 ≤ registration.tolerance ∧
  0 < (registration.geometry.referenceAperture.add trace.stages.reference.opening).lower ∧
  0 < (registration.geometry.referenceAperture.add trace.stages.changed.opening).lower

instance (selection : Selection) (registration : Registration) (trace : Trace) :
    Decidable (Admitted selection registration trace) := by
  unfold Admitted
  infer_instance

structure Checked (selection : Selection) (registrationBytes traceBytes resultBytes : List UInt8) where
  registration : Registration
  trace : Trace
  result : Result
  originalRegistration : decodeBytes decodeRegistration registrationBytes wireLimits = some registration
  originalTrace : decodeBytes decodeTrace traceBytes wireLimits = some trace
  originalResult : decodeBytes decodeResult resultBytes wireLimits = some result
  admitted : Admitted selection registration trace
  exactResult : result = project selection registration trace

private def decoded? (decoder : Value → Option α) (bytes : List UInt8) :
    Option { value // decodeBytes decoder bytes wireLimits = some value } :=
  (decodeBytes decoder bytes wireLimits).attach

private theorem decoded_eq_some {decoder : Value → Option α} {bytes value}
    (exact : decodeBytes decoder bytes wireLimits = some value) :
    decoded? decoder bytes = some ⟨value, exact⟩ :=
  Option.attach_eq_some_iff.mpr exact

def replay (selection : Selection) (registrationBytes traceBytes resultBytes : List UInt8) :
    Option (Checked selection registrationBytes traceBytes resultBytes) := do
  let registration ← decoded? decodeRegistration registrationBytes
  let trace ← decoded? decodeTrace traceBytes
  let result ← decoded? decodeResult resultBytes
  if accepted : Admitted selection registration.val trace.val ∧
      result.val = project selection registration.val trace.val then
    some ⟨registration.val, trace.val, result.val, registration.property, trace.property, result.property,
      accepted.1, accepted.2⟩
  else none

/-- A verifier may establish each exact original decoding independently. -/
theorem replay_eq_some {selection registrationBytes traceBytes resultBytes}
    (checked : Checked selection registrationBytes traceBytes resultBytes) :
    replay selection registrationBytes traceBytes resultBytes = some checked := by
  obtain ⟨_, _, _, registered, traced, reported, admitted, exact⟩ := checked
  simp only [replay, decoded_eq_some registered, decoded_eq_some traced, decoded_eq_some reported,
    Bind.bind, Option.bind_some, dif_pos (And.intro admitted exact)]

theorem replay_refuses_mismatch {selection registrationBytes traceBytes resultBytes registration trace result}
    (registered : decodeBytes decodeRegistration registrationBytes wireLimits = some registration)
    (traced : decodeBytes decodeTrace traceBytes wireLimits = some trace)
    (reported : decodeBytes decodeResult resultBytes wireLimits = some result)
    (rejected : ¬ (Admitted selection registration trace ∧ result = project selection registration trace)) :
    replay selection registrationBytes traceBytes resultBytes = none := by
  simp only [replay, decoded_eq_some registered, decoded_eq_some traced, decoded_eq_some reported,
    Bind.bind, Option.bind_some, dif_neg rejected]

theorem replay_original_projection {selection registrationBytes traceBytes resultBytes}
    (checked : Checked selection registrationBytes traceBytes resultBytes) :
    (∃ rg, Grammar.ByteDocument registrationBytes rg ∧ Grammar.Admissible wireLimits registrationBytes rg ∧
      decodeRegistration rg = some checked.registration) ∧
    (∃ tr, Grammar.ByteDocument traceBytes tr ∧ Grammar.Admissible wireLimits traceBytes tr ∧
      decodeTrace tr = some checked.trace) ∧
    (∃ out, Grammar.ByteDocument resultBytes out ∧ Grammar.Admissible wireLimits resultBytes out ∧
      decodeResult out = some checked.result) ∧
    checked.result = project selection checked.registration checked.trace :=
  ⟨decodeBytes_sound checked.originalRegistration, decodeBytes_sound checked.originalTrace,
    decodeBytes_sound checked.originalResult, checked.exactResult⟩

/-- Each selected stage encloses the signed ideal flow and reported-minus-ideal
    residual for points in its supplied bands. This is conditional on the domain
    identification and flow model assumed in the registered request. -/
theorem replay_original_stage_enclosure {selection registrationBytes traceBytes resultBytes}
    (checked : Checked selection registrationBytes traceBytes resultBytes) (which : Plateau)
    (point : StageValues)
    (inside : point.Within checked.registration.geometry (checked.trace.stages.atPlateau which)) :
    let row := checked.result.stages.atPlateau which
    row.expectedFlow.Contains point.idealFlow ∧ row.residual.Contains (point.reportedFlow - point.idealFlow) ∧
    |point.reportedFlow - point.idealFlow| ≤ row.residualAbsoluteUpper := by
  obtain ⟨_, _, _, _, _, _, _, _, geom, _, reference, changed⟩ := checked.admitted
  rw [checked.exactResult]
  cases which with
  | reference => exact project_stage_encloses geom reference inside _
  | changed => exact project_stage_encloses geom changed inside _

theorem replay_original_stage_tolerance {selection registrationBytes traceBytes resultBytes}
    (checked : Checked selection registrationBytes traceBytes resultBytes) (which : Plateau)
    (point : StageValues)
    (inside : point.Within checked.registration.geometry (checked.trace.stages.atPlateau which)) :
    let row := checked.result.stages.atPlateau which
    (row.decision = .within → |point.reportedFlow - point.idealFlow| ≤ row.tolerance) ∧
    (row.decision = .outside → row.tolerance < |point.reportedFlow - point.idealFlow|) := by
  have residual := (replay_original_stage_enclosure checked which point inside).2.1
  rw [checked.exactResult] at residual ⊢
  cases which <;> exact ⟨fun assessment => within_tolerance_sound assessment residual,
    fun assessment => outside_tolerance_sound assessment residual⟩

#print axioms replay_eq_some
#print axioms replay_refuses_mismatch
#print axioms replay_original_projection
#print axioms replay_original_stage_enclosure
#print axioms replay_original_stage_tolerance

end GeoLean.Oil.R02.FractureConductanceSource
