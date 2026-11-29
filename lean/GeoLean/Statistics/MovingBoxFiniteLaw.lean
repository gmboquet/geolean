import GeoLean.Wire.Fields
import Mathlib.Tactic.Linarith

/-! Original DF04 moving-box finite-law interpretation. The observation bands
    are conditional history inputs. No random stream or field law is inferred. -/
namespace GeoLean.Statistics.MovingBoxFiniteLaw
open GeoLean.Wire GeoLean.Wire.Fields

structure Readout where
  mass : ℚ
  lower : ℚ
  upper : ℚ
  supported : Bool
  deriving Repr, DecidableEq

def Readout.event (threshold : ℚ) (row : Readout) : String :=
  if !row.supported then "UNRESOLVED_HISTORY"
  else if threshold ≤ row.lower then "CERTAIN_AT_OR_ABOVE"
  else if row.upper < threshold then "CERTAIN_BELOW"
  else "ENCLOSURE_STRADDLES_THRESHOLD"

def Readout.lowerMass (threshold : ℚ) (row : Readout) : ℚ :=
  if row.supported = true ∧ threshold ≤ row.lower then row.mass else 0

def Readout.upperMass (threshold : ℚ) (row : Readout) : ℚ :=
  if row.supported = true ∧ row.upper < threshold then 0 else row.mass

def indicator (threshold value : ℚ) : ℚ :=
  if threshold ≤ value then 1 else 0

private theorem contribution {threshold value : ℚ} {row : Readout} (nonnegative : 0 ≤ row.mass)
    (enclosed : row.supported = true → row.lower ≤ value ∧ value ≤ row.upper) :
    row.lowerMass threshold ≤ row.mass * indicator threshold value ∧
      row.mass * indicator threshold value ≤ row.upperMass threshold := by
  by_cases supported : row.supported = true
  · obtain ⟨lo, hi⟩ := enclosed supported
    by_cases selected : threshold ≤ value
    · have notBelow : ¬ row.upper < threshold := by linarith
      by_cases definite : threshold ≤ row.lower <;>
        simp [Readout.lowerMass, Readout.upperMass, indicator, supported, selected, notBelow, definite, nonnegative]
    · have notAbove : ¬ threshold ≤ row.lower := by linarith
      by_cases definite : row.upper < threshold <;>
        simp [Readout.lowerMass, Readout.upperMass, indicator, supported, selected, notAbove, definite, nonnegative]
  · by_cases selected : threshold ≤ value <;>
      simp [Readout.lowerMass, Readout.upperMass, indicator, supported, selected, nonnegative]

structure TwoCase where
  first : Readout
  second : Readout
  threshold : ℚ
  deriving Repr, DecidableEq

def TwoCase.enclosure (study : TwoCase) : ℚ × ℚ :=
  (study.first.lowerMass study.threshold + study.second.lowerMass study.threshold,
   study.first.upperMass study.threshold + study.second.upperMass study.threshold)

def TwoCase.eventMass (study : TwoCase) (firstValue secondValue : ℚ) : ℚ :=
  study.first.mass * indicator study.threshold firstValue + study.second.mass * indicator study.threshold secondValue

/-- Conditional inclusion for every completion of the accepted history bands.
    An unsupported history contributes its entire atom only to the upper bound. -/
theorem probability_enclosure {study : TwoCase} {firstValue secondValue : ℚ}
    (firstMass : 0 ≤ study.first.mass) (secondMass : 0 ≤ study.second.mass)
    (first : study.first.supported = true → study.first.lower ≤ firstValue ∧ firstValue ≤ study.first.upper)
    (second : study.second.supported = true → study.second.lower ≤ secondValue ∧ secondValue ≤ study.second.upper) :
    study.enclosure.1 ≤ study.eventMass firstValue secondValue ∧
      study.eventMass firstValue secondValue ≤ study.enclosure.2 := by
  have firstBound := contribution (threshold := study.threshold) firstMass first
  have secondBound := contribution (threshold := study.threshold) secondMass second
  exact ⟨add_le_add firstBound.1 secondBound.1, add_le_add firstBound.2 secondBound.2⟩

structure Accepted where
  study : TwoCase
  firstPositive : 0 < study.first.mass
  secondPositive : 0 < study.second.mass
  totalMass : study.first.mass + study.second.mass = 1

theorem Accepted.event_mass_enclosed (checked : Accepted) {firstValue secondValue : ℚ}
    (first : checked.study.first.supported = true →
      checked.study.first.lower ≤ firstValue ∧ firstValue ≤ checked.study.first.upper)
    (second : checked.study.second.supported = true →
      checked.study.second.lower ≤ secondValue ∧ secondValue ≤ checked.study.second.upper) :
    checked.study.enclosure.1 ≤ checked.study.eventMass firstValue secondValue ∧
      checked.study.eventMass firstValue secondValue ≤ checked.study.enclosure.2 :=
  probability_enclosure checked.firstPositive.le checked.secondPositive.le first second

abbrev Bytes := List UInt8
abbrev Document := List (String × Value)
abbrev ReadOriginal := String → Option Bytes

private def doc (value : Value) : Option Document := match value with
  | .object fields => some fields
  | _ => none

private def text (value : Value) : Option String := match value with
  | .string s => some s
  | _ => none

private def str (name : String) (fields : Document) : Option String :=
  (field? fields name).bind text

private def num (bits : Nat) (name : String) (fields : Document) : Option ℚ :=
  (field? fields name).bind (rational? bits)

private def expect (fields : Document) (name expected : String) : Option Unit :=
  (field? fields name).bind (literal? expected)

private def expectFalse (fields : Document) (name : String) : Option Unit := do
  let .bool false ← field? fields name | none
  pure ()

private def digest (pin : String) : Bool :=
  let chars := pin.toList
  chars.take 7 == "sha256:".toList && chars.length == 71 &&
    (chars.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

private def raw (limits : Limits) (hash : Bytes → String) (resolve : ReadOriginal) (pin : String) : Option Bytes := do
  guard (digest pin)
  let bytes ← resolve pin
  guard (!bytes.isEmpty && bytes.length ≤ limits.bytes && hash bytes == pin)
  pure bytes

private def original (limits : Limits) (hash : Bytes → String) (resolve : ReadOriginal) (pin : String) : Option Document :=
  (raw limits hash resolve pin).bind (fun bytes => decodeBytes doc bytes limits)

private def member (name : String) (fields : Document) : Option Document :=
  (field? fields name).bind doc

private def array (name : String) (fields : Document) : Option (List Value) :=
  (field? fields name).bind (array? some)

private def atom (bits : Nat) (value : Value) : Option (String × ℚ) := do
  let row ← object? ["mass", "value"] value
  let scalar ← (field? row "value").bind (object? ["kind", "value"])
  expect scalar "kind" "string"
  let name ← str "value" scalar
  let mass ← num bits "mass" row
  guard (!name.isEmpty && mass > 0)
  pure (name, mass)

private structure EventTarget where
  grid : String
  box : String
  time : ℚ
  threshold : ℚ
  deriving DecidableEq

private def eventTarget (bits : Nat) (fields : Document) : Option EventTarget := do
  let value ← (field? fields "event_target").bind
    (object? ["receiver_grid_digest", "box", "time_s", "minimum_kg"])
  let box ← str "box" value
  guard (box == "left" || box == "right")
  let grid ← str "receiver_grid_digest" value
  let time ← num bits "time_s" value
  let threshold ← num bits "minimum_kg" value
  guard (digest grid)
  pure ⟨grid, box, time, threshold⟩

private def checkHistory (limits : Limits) (bits : Nat) (hash : Bytes → String) (resolve : ReadOriginal)
    (target : EventTarget) (selectedAtom : String × ℚ) (ensembleCase proofCase : Value) : Option Readout := do
  let selected ← object? ["id", "history_request_digest", "history_report_digest"] ensembleCase
  let proof ← object? ["id", "source_sha256", "binding", "history_request_sha256", "history_report_sha256",
    "model_sha256", "schedule_sha256", "donor_grid_sha256", "receiver_grid_sha256", "target",
    "history_status", "event_status", "law_mass"] proofCase
  expect selected "id" selectedAtom.1
  expect proof "id" selectedAtom.1
  let sourcePin ← str "source_sha256" proof
  let _ ← raw limits hash resolve sourcePin
  let sourceBinding ← str "binding" proof
  guard (!sourceBinding.isEmpty)
  let requestPin ← str "history_request_digest" selected
  let reportPin ← str "history_report_digest" selected
  expect proof "history_request_sha256" requestPin
  expect proof "history_report_sha256" reportPin
  expect proof "receiver_grid_sha256" target.grid
  let mass ← num bits "law_mass" proof
  guard (mass == selectedAtom.2)

  let request ← original limits hash resolve requestPin
  expect request "format" "scicert-moving-box-history-request/1"
  let modelPin ← str "model_digest" request
  let schedulePin ← str "geometry_request_digest" request
  expect proof "model_sha256" modelPin
  expect proof "schedule_sha256" schedulePin
  let model ← original limits hash resolve modelPin
  expect model "format" "scicert-moving-box-stock-model/1"
  let schedule ← original limits hash resolve schedulePin
  expect schedule "format" "scicert-moving-box-exchange-schedule-request/1"
  expect schedule "destination_grid" target.grid
  let donor ← str "source_grid" schedule
  expect proof "donor_grid_sha256" donor
  let _ ← raw limits hash resolve donor
  let _ ← raw limits hash resolve target.grid

  let requested ← (field? request "target").bind (object? ["time_s", "box", "maximum_absolute_error_kg"])
  expect requested "box" target.box
  let time ← num bits "time_s" requested
  let cap ← num bits "maximum_absolute_error_kg" requested
  guard (time == target.time && cap ≥ 0)
  let report ← original limits hash resolve reportPin
  expect report "format" "scicert-moving-box-history-report/1"
  expect report "request_digest" requestPin
  let last ← (← array "stages" report).getLast?.bind doc
  let [_, final] ← array "interval_s" last | none
  let finalTime ← rational? bits final
  let stock ← member "closing_stocks_kg" last
  let center ← num bits target.box stock
  guard (finalTime == time)

  let readout ← (field? proof "target").bind (object? [
    "time_s", "box", "maximum_absolute_error_kg", "value_kg", "bound_kg", "enclosure_kg"])
  expect readout "box" target.box
  let readoutTime ← num bits "time_s" readout
  let readoutCap ← num bits "maximum_absolute_error_kg" readout
  let readoutCenter ← num bits "value_kg" readout
  let radius ← num bits "bound_kg" readout
  let [lower, upper] ← (field? readout "enclosure_kg").bind (array? (rational? bits)) | none
  guard (time == readoutTime && cap == readoutCap && center == readoutCenter &&
    0 ≤ radius && lower == center - radius && upper == center + radius)
  let supported := decide (radius ≤ cap)
  let result := Readout.mk mass lower upper supported
  expect proof "history_status" (if supported then "CONDITIONAL_FINITE_STOCK_BOUND" else "OPEN")
  expect proof "event_status" (result.event target.threshold)
  pure result

/-- Read the adopted original closure through the caller's hash and original
    provider. The host supplies the measured SHA-256 function and independent
    selection. The stock radius is an explicit conditional history premise. -/
def check (limits : Limits) (bits : Nat) (hash : Bytes → String) (resolve : ReadOriginal)
    (publicationPin requestPin : String) : Option Accepted := do
  let publication ← original limits hash resolve publicationPin
  expect publication "format" "scicert-moving-box-ensemble-proof-inputs/1"
  expect publication "proof_request_sha256" requestPin
  expectFalse publication "kernel_checked"
  let files ← member "files" publication
  let readPublished : ReadOriginal := fun pin => do
    let ref ← (field? files pin).bind (object? ["path", "sha256", "bytes"])
    expect ref "sha256" pin
    expect ref "path" ("objects/" ++ String.mk (pin.toList.drop 7))
    let count ← (field? ref "bytes").bind (natural? limits.bytes)
    let bytes ← raw limits hash resolve pin
    guard (count == bytes.length)
    pure bytes
  let proof ← original limits hash readPublished requestPin
  expect proof "format" "scicert-moving-box-ensemble-proof-request/1"
  expect proof "check" "W43-LANG01"
  expect proof "intake" "GEOLEAN-IN-W43-LANG01"
  expect proof "producer" "GL-W43-LANG01-HANDOFF"
  expect proof "related_statistical_intake" "GEOLEAN-IN-W44-LANG01"
  expectFalse proof "kernel_checked"
  expectFalse proof "statistical_independence_established"
  expectFalse proof "empirical_qualification_established"
  let ensemblePin ← str "ensemble_manifest_sha256" proof
  expect publication "ensemble_manifest_sha256" ensemblePin
  let ensemble ← original limits hash readPublished ensemblePin
  expect ensemble "format" "scicert-moving-box-ensemble-publication/1"
  let binding ← str "ensemble_binding" proof
  expect ensemble "binding" binding
  let candidate ← member "candidate" proof
  for key in ["checker_build", "registry_digest"] do
    let pin ← str key candidate
    expect ensemble key pin
    guard (digest pin)
  let roles ← member "ensemble_originals" proof
  for key in ["source_sha256", "request_sha256", "packet_sha256", "sampling_request_sha256", "workflow_sha256"] do
    let pin ← str key roles
    expect ensemble key pin
    let _ ← raw limits hash readPublished pin
    pure ()
  let request ← original limits hash readPublished (← str "request_sha256" roles)
  expect request "format" "scicert-moving-box-ensemble-request/1"
  let packet ← original limits hash readPublished (← str "packet_sha256" roles)
  expect packet "format" "scicert-moving-box-ensemble-report/1"
  expect packet "request_digest" (← str "request_sha256" roles)
  let trace ← member "sampling" packet
  expect trace "status" (← str "sampling_status" proof)
  expect trace "stop_reason" (← str "stop_reason" proof)
  let samplingPin ← str "sampling_request_sha256" roles
  expect request "sampling_request_digest" samplingPin
  let sampling ← original limits hash readPublished samplingPin
  expect sampling "format" "scicert-language-v1-sampling-request/1"
  let law ← member "law" sampling
  expect law "format" "scicert-language-v1-finite-law/1"
  let [firstAtom, secondAtom] ← (field? law "atoms").bind (array? (atom bits)) | none
  guard (firstAtom.1 != secondAtom.1 && firstAtom.2 + secondAtom.2 == 1)
  let event ← eventTarget bits request
  let claimedEvent ← eventTarget bits proof
  guard (event == claimedEvent)
  let [firstSelected, secondSelected] ← array "cases" request | none
  let [firstProof, secondProof] ← array "cases" proof | none
  let historyReports ← member "generated_history_reports" ensemble
  guard (historyReports.length == 2)
  for (selected, atom) in [(firstSelected, firstAtom), (secondSelected, secondAtom)] do
    let originalCase ← doc selected
    expect historyReports atom.1 (← str "history_report_digest" originalCase)
  let first ← checkHistory limits bits hash readPublished event firstAtom firstSelected firstProof
  let second ← checkHistory limits bits hash readPublished event secondAtom secondSelected secondProof
  let study := TwoCase.mk first second event.threshold
  let enclosure ← (field? proof "nominal_event_probability_enclosure").bind (object? ["lower", "upper"])
  guard (study.enclosure.1 == (← num bits "lower" enclosure) && study.enclosure.2 == (← num bits "upper" enclosure))
  if valid : 0 < first.mass ∧ 0 < second.mass ∧ first.mass + second.mass = 1 then
    pure ⟨study, valid.1, valid.2.1, valid.2.2⟩
  else none

#print axioms probability_enclosure
#print axioms Accepted.event_mass_enclosed
end GeoLean.Statistics.MovingBoxFiniteLaw
