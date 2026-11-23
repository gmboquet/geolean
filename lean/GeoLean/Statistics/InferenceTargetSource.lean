import GeoLean.Statistics.InferenceTarget
import GeoLean.Statistics.StatisticalProgramReplay

/-! Strict original-byte admission of selected inference targets and diagnostics. -/
namespace GeoLean.Statistics.InferenceTargetSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference decodeStopping)
open GeoLean.Wire

private abbrev rational? := Fields.rational? 256

private def reference? (fields : List (String × Value)) (name : String) : Option SourceIndex := do
  decodeSourceReference (← Fields.field? fields name)

private def conditioning? (value : Value) : Option Conditioning := do
  let .object fields := value | none
  let branch := fun keys => Fields.object? ("kind" :: keys) value
  match ← Fields.field? fields "kind" with
  | .string "full" =>
    let fields ← branch ["observation"]
    return .full (← reference? fields "observation")
  | .string "summary" =>
    let fields ← branch ["summary_map", "observed_summary"]
    return .summary (← reference? fields "summary_map") (← reference? fields "observed_summary")
  | .string "approximate" =>
    let fields ← branch ["summary_map", "observed_summary", "discrepancy", "tolerance"]
    return .approximate (← reference? fields "summary_map") (← reference? fields "observed_summary")
      (← reference? fields "discrepancy") (← rational? (← Fields.field? fields "tolerance"))
  | _ => none

private def endpoint? : Value → Option BoundClaim
  | .string "outer" => some .outer
  | .string "sharp" => some .sharp
  | .string "attained" => some .attained
  | _ => none

private def alignment? (value : Value) : Option Alignment := do
  let fields ← Fields.object? ["kind", "original"] value
  let original ← reference? fields "original"
  match ← Fields.field? fields "kind" with
  | .string "common_target" => return .commonTarget original
  | .string "transported" => return .transported original
  | _ => none

private def hypothesis? (value : Value) : Option Hypothesis := do
  let .object fields := value | none
  match ← Fields.field? fields "kind" with
  | .string "point_null" =>
    let fields ← Fields.object? ["kind", "value"] value
    return .pointNull (← rational? (← Fields.field? fields "value"))
  | .string "equivalence" =>
    let fields ← Fields.object? ["kind", "lower", "upper"] value
    return .equivalence (← rational? (← Fields.field? fields "lower")) (← rational? (← Fields.field? fields "upper"))
  | _ => none

private def direction? : Value → Option Direction
  | .string "minimize" => some .minimize
  | .string "maximize" => some .maximize
  | _ => none

private def evolution? (value : Value) : Option WindowEvolution := do
  let fields ← Fields.object? ["kind", "original"] value
  let original ← reference? fields "original"
  match ← Fields.field? fields "kind" with
  | .string "stationary" => return .stationary original
  | .string "varying" => return .varying original
  | _ => none

def decodeTarget (value : Value) : Option Target := do
  let .object fields := value | none
  let branch := fun keys => Fields.object? ("kind" :: keys) value
  match ← Fields.field? fields "kind" with
  | .string "posterior" =>
    let fields ← branch ["law", "simulator", "prior", "conditioning"]
    return .posterior (← reference? fields "law") (← reference? fields "simulator") (← reference? fields "prior")
      (← conditioning? (← Fields.field? fields "conditioning"))
  | .string "deterministic_inverse" =>
    let fields ← branch ["forward", "compatible_class", "measurements"]
    return .deterministicInverse (← reference? fields "forward") (← reference? fields "compatible_class")
      (← reference? fields "measurements")
  | .string "observational" =>
    let fields ← branch ["law", "population", "measurement_support"]
    return .observational (← reference? fields "law") (← reference? fields "population")
      (← reference? fields "measurement_support")
  | .string "causal" =>
    let fields ← branch ["compatible_class", "observed_law", "intervention", "lower_claim", "upper_claim"]
    return .causal (← reference? fields "compatible_class") (← reference? fields "observed_law")
      (← reference? fields "intervention") (← endpoint? (← Fields.field? fields "lower_claim"))
      (← endpoint? (← Fields.field? fields "upper_claim"))
  | .string "learned" =>
    let fields ← branch ["evaluation_law", "predictor", "evaluation_population", "loss"]
    return .learned (← reference? fields "evaluation_law") (← reference? fields "predictor")
      (← reference? fields "evaluation_population") (← reference? fields "loss")
  | .string "meta_analysis" =>
    let fields ← branch ["study_roster", "dependence_law", "alignment"]
    return .metaAnalysis (← reference? fields "study_roster") (← reference? fields "dependence_law")
      (← alignment? (← Fields.field? fields "alignment"))
  | .string "hypothesis" =>
    let fields ← branch ["law", "population", "registration", "comparison"]
    return .hypothesis (← reference? fields "law") (← reference? fields "population")
      (← reference? fields "registration") (← hypothesis? (← Fields.field? fields "comparison"))
  | .string "optimization" =>
    let fields ← branch ["feasible_class", "objective", "direction", "requested_gap"]
    return .optimization (← reference? fields "feasible_class") (← reference? fields "objective")
      (← direction? (← Fields.field? fields "direction")) (← rational? (← Fields.field? fields "requested_gap"))
  | .string "streaming" =>
    let fields ← branch ["law", "window", "evolution", "stopping"]
    return .streaming (← reference? fields "law") (← reference? fields "window")
      (← evolution? (← Fields.field? fields "evolution")) (← decodeStopping (← Fields.field? fields "stopping"))
  | _ => none

def decodeRequest (value : Value) : Option Request := do
  let fields ← Fields.object? ["format", "original", "candidate", "estimand", "method", "output_type", "target"] value
  Fields.literal? "geolean-inference-target-request/1" (← Fields.field? fields "format")
  return ⟨← reference? fields "original", ← reference? fields "candidate", ← reference? fields "estimand",
    ← reference? fields "method", ← GeoLean.Scientific.MeasureSource.type? (← Fields.field? fields "output_type"),
    ← decodeTarget (← Fields.field? fields "target")⟩

private def purpose? : Value → Option DiagnosticPurpose
  | .string "simulation_rank" => some .simulationRank
  | .string "convergence" => some .convergence
  | .string "numerical_residual" => some .numericalResidual
  | .string "predictive_check" => some .predictiveCheck
  | _ => none

def decodeDiagnostic (value : Value) : Option Diagnostic := do
  let fields ← Fields.object? ["format", "selected", "purpose", "evaluation_scope", "outcome"] value
  Fields.literal? "geolean-inference-diagnostic/1" (← Fields.field? fields "format")
  return ⟨← decodeRequest (← Fields.field? fields "selected"), ← purpose? (← Fields.field? fields "purpose"),
    ← reference? fields "evaluation_scope", ← reference? fields "outcome"⟩

structure RequestCertificate (requestBytes : List UInt8) (limits : Limits) where
  selected : Request
  decoded : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  valid : selected.Valid

structure DiagnosticCertificate {requestBytes : List UInt8} {limits : Limits}
    (request : RequestCertificate requestBytes limits) (diagnosticBytes : List UInt8) where
  diagnostic : Diagnostic
  decoded : Fields.decodeBytes decodeDiagnostic diagnosticBytes limits = some diagnostic
  same_request : diagnostic.selected = request.selected

inductive Failure where
  | requestRejected
  | invalidTarget
  | diagnosticRejected
  | diagnosticRequestMismatch
  | resultRejected
  | resultRequestMismatch
  | resultProfileMismatch
  | nativeProfileMismatch
  deriving DecidableEq, Repr

def replayRequest (requestBytes : List UInt8) (limits : Limits) : Except Failure (RequestCertificate requestBytes limits) :=
  match decoded : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    if valid : selected.Valid then .ok ⟨selected, decoded, valid⟩ else .error .invalidTarget

def replayDiagnostic {requestBytes : List UInt8} {limits : Limits}
    (request : RequestCertificate requestBytes limits) (diagnosticBytes : List UInt8) :
    Except Failure (DiagnosticCertificate request diagnosticBytes) :=
  match decoded : Fields.decodeBytes decodeDiagnostic diagnosticBytes limits with
  | none => .error .diagnosticRejected
  | some diagnostic =>
    if exact : diagnostic.selected = request.selected then .ok ⟨diagnostic, decoded, exact⟩
    else .error .diagnosticRequestMismatch

theorem RequestCertificate.original_document {requestBytes : List UInt8} {limits : Limits}
    (certificate : RequestCertificate requestBytes limits) :
    ∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected :=
  Fields.decodeBytes_sound certificate.decoded

theorem DiagnosticCertificate.original_document {requestBytes bytes : List UInt8} {limits : Limits}
    {request : RequestCertificate requestBytes limits} (certificate : DiagnosticCertificate request bytes) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decodeDiagnostic value = some certificate.diagnostic :=
  Fields.decodeBytes_sound certificate.decoded

def DiagnosticCertificate.describe {requestBytes bytes : List UInt8} {limits : Limits}
    {request : RequestCertificate requestBytes limits} (certificate : DiagnosticCertificate request bytes)
    (conclusion : Request → Prop) : Report request.selected conclusion :=
  .diagnostic certificate.diagnostic certificate.same_request

theorem DiagnosticCertificate.descriptive_authority {requestBytes bytes : List UInt8} {limits : Limits}
    {request : RequestCertificate requestBytes limits} (certificate : DiagnosticCertificate request bytes)
    (conclusion : Request → Prop) : (certificate.describe conclusion).authority = .descriptive :=
  rfl

structure ResultPacket (Profile : Type) where
  selected : Request
  profile : Profile
  deriving DecidableEq

def decodeResultPacket {Profile : Type} (format : String) (decode : Value → Option Profile)
    (value : Value) : Option (ResultPacket Profile) := do
  let fields ← Fields.object? ["format", "selected", "profile"] value
  Fields.literal? format (← Fields.field? fields "format")
  return ⟨← decodeRequest (← Fields.field? fields "selected"), ← decode (← Fields.field? fields "profile")⟩

structure ResultCertificate {Profile : Type} (decode : Value → Option (ResultPacket Profile))
    (corresponds : Profile → Request → Prop) {requestBytes : List UInt8} {limits : Limits}
    (request : RequestCertificate requestBytes limits) (resultBytes : List UInt8) where
  packet : ResultPacket Profile
  decoded : Fields.decodeBytes decode resultBytes limits = some packet
  same_request : packet.selected = request.selected
  same_profile : corresponds packet.profile request.selected

def replayResult {Profile : Type} (decode : Value → Option (ResultPacket Profile)) (corresponds : Profile → Request → Prop)
    [∀ profile selected, Decidable (corresponds profile selected)]
    {requestBytes : List UInt8} {limits : Limits} (request : RequestCertificate requestBytes limits)
    (resultBytes : List UInt8) : Except Failure (ResultCertificate decode corresponds request resultBytes) :=
  match decoded : Fields.decodeBytes decode resultBytes limits with
  | none => .error .resultRejected
  | some packet =>
    if exact : packet.selected = request.selected then
      if profile : corresponds packet.profile request.selected then .ok ⟨packet, decoded, exact, profile⟩
      else .error .resultProfileMismatch
    else .error .resultRequestMismatch

/-- Match the admitted report to the separately reconstructed native projection. -/
def ResultCertificate.bindProfile {Profile : Type} [DecidableEq Profile]
    {decode : Value → Option (ResultPacket Profile)} {corresponds : Profile → Request → Prop}
    {requestBytes bytes : List UInt8} {limits : Limits}
    {request : RequestCertificate requestBytes limits} (certificate : ResultCertificate decode corresponds request bytes)
    (expected : Profile) :
    Except Failure {checked : ResultCertificate decode corresponds request bytes // checked.packet.profile = expected} :=
  if same : certificate.packet.profile = expected then .ok ⟨certificate, same⟩
  else .error .nativeProfileMismatch

theorem ResultCertificate.original_document {Profile : Type} {decode : Value → Option (ResultPacket Profile)}
    {corresponds : Profile → Request → Prop} {requestBytes bytes : List UInt8} {limits : Limits}
    {request : RequestCertificate requestBytes limits} (certificate : ResultCertificate decode corresponds request bytes) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some certificate.packet :=
  Fields.decodeBytes_sound certificate.decoded

#print axioms RequestCertificate.original_document
#print axioms DiagnosticCertificate.original_document
#print axioms DiagnosticCertificate.descriptive_authority
#print axioms ResultCertificate.original_document

end GeoLean.Statistics.InferenceTargetSource
