import GeoLean.Validation.DatedControlProjection
import Lean.Data.Json

namespace GeoLean.DatedControlReadingFixture

open GeoLean.General (SourceIndex)
open GeoLean.Validation.DatedControls
open GeoLean.Validation.SharedBiasOriginals (Document)
open Lean (Json toJson)

-- Synthetic host-measured pins for each case. The checkers parse every original.
private def pin (tag : String) : SourceIndex :=
  ⟨"sha256:" ++ "00000000000000000000000000000000000000000000000000000000000000" ++ tag, 1⟩

private def reference (source : SourceIndex) : Json :=
  Json.mkObj [("sha256", .str source.digest), ("bytes", toJson source.bytes)]

private def original (tag : String) (value : Json) : Document :=
  let bytes := value.compress.toUTF8.data.toList
  ⟨bytes, {(pin tag) with bytes := bytes.length}⟩

private def axisFields (direction : String) : List (String × Json) :=
  [("convention_id", .str "BP1950-kyr/v1"), ("canonical_meaning", .str "years-CE/v1"),
    ("unit", .str "kiloyear"), ("direction", .str direction), ("epoch_offset", .str "1950/1")]

private def epochDocument := original "04" (Json.mkObj [
  ("format", .str "geolean-dated-control-epoch-authority/1"), ("axes", .arr #[Json.mkObj (axisFields "reverse")])])

private def axis (direction : String) : Json :=
  Json.mkObj (("source_digest", .str epochDocument.measured.digest) :: axisFields direction)

private def scope : StudyScope := ⟨pin "01", pin "02", pin "03", "history", epochDocument.measured⟩

private def scopeJson : Json :=
  Json.mkObj [("hypothesis", reference scope.hypothesis), ("protocol", reference scope.protocol),
    ("archive", reference scope.archive), ("history", .str scope.history),
    ("epoch_authority", reference scope.epochAuthority)]

private def primaryCurve := original "31" (.str "primary curve")
private def alternateCurve := original "32" (.str "alternate curve")
private def lab := original "33" (.str "laboratory evidence")
private def reservoir := original "34" (.str "reservoir evidence")
private def systematic := original "35" (.str "systematic evidence")

private def interval (lo hi : String) : Json := Json.mkObj [("lower", .str lo), ("upper", .str hi)]

private def correction (source : Document) (bounds : String × String) : Json :=
  Json.mkObj [("original", reference source.measured), ("band_years", interval bounds.1 bounds.2)]

private def modeBasis (name : String) (curve : Document)
    (laboratory reservoirBias systematicBias : String × String) : Json :=
  Json.mkObj [("id", .str name), ("curve", reference curve.measured), ("laboratory", correction lab laboratory),
    ("reservoir", correction reservoir reservoirBias), ("systematic", correction systematic systematicBias)]

private def basisDocument := original "11" (Json.mkObj [
  ("format", .str "geolean-dated-control-calibration-basis/1"), ("scope", scopeJson),
  ("control", .str "anchor"), ("specimen", reference (pin "21")), ("location", reference (pin "10")),
  ("systematic_group", reference (pin "13")), ("axis", axis "reverse"), ("issued_at", toJson (7 : ℕ)),
  ("modes", .arr #[modeBasis "primary" primaryCurve ("-2/1", "1/1") ("10/1", "20/1") ("-3/1", "4/1"),
    modeBasis "alternate" alternateCurve ("5/1", "6/1") ("50/1", "60/1") ("-7/1", "-6/1")])])

private def control : Control :=
  ⟨"anchor", pin "21", pin "10", basisDocument.measured, pin "12", pin "13", .independent⟩

private def controlFields : List (String × Json) :=
  [("specimen", reference control.specimen), ("role", .str "independent"),
    ("location", reference control.location), ("calibration", reference control.calibration),
    ("mechanism", reference control.mechanism)]

private def studyDocument := original "20" (Json.mkObj [
  ("format", .str "geolean-source-bound-dated-controls/1"), ("scope", scopeJson), ("adopted_at", toJson (10 : ℕ)),
  ("controls", .arr #[Json.mkObj ([("id", .str control.name),
    ("systematic_group", reference control.systematicGroup)] ++ controlFields)]),
  ("contacts", .arr #[]), ("prior_specimens", .arr #[]), ("prior_readings", .arr #[])])

private def modeReading (name : String) (curve : SourceIndex) (lo hi : String) : Json :=
  Json.mkObj [("id", .str name), ("curve", reference curve), ("calibrated", interval lo hi)]

private def primary := modeReading "primary" primaryCurve.measured "1/1" "2/1"
private def alternate := modeReading "alternate" alternateCurve.measured "3/1" "3/1"

private def body (changes : List (String × Json) := []) : Document :=
  let fields := [("format", Json.str "geolean-dated-control-reading/1"), ("scope", scopeJson),
    ("study", reference studyDocument.measured), ("control", .str control.name), ("axis", axis "reverse"),
    ("available_at", toJson (15 : ℕ)), ("modes", .arr #[alternate, primary])] ++ controlFields
  original "60" (Json.mkObj (fields.map (fun (name, value) => (name, (changes.lookup name).getD value))))

private def releaseDocument (expected : Option SourceIndex) := original "40" (Json.mkObj [
  ("format", .str "geolean-dated-control-release/1"), ("scope", scopeJson), ("study", reference studyDocument.measured),
  ("published_at", toJson (20 : ℕ)), ("dates", .arr #[Json.mkObj [("control", .str control.name),
    ("specimen", reference control.specimen), ("role", .str "independent"),
    ("reading", (expected.map (fun pin => Json.mkObj [("original", reference pin),
      ("available_at", toJson (15 : ℕ))])).getD .null)]])])

private abbrev ReplayResult := Option (Except DateReadingFailure (Option (List (ModeReading × (ℚ × ℚ)))))

private def replay (expected : Option SourceIndex) (raw : Option Document) (chosen : Control := control) :
    ReplayResult := do
  let selected : StudySelection := ⟨studyDocument.measured, scope, 10⟩
  let study ← (preflightStudy selected studyDocument {bytes := 65536}).toOption
  let manifest := releaseDocument expected
  let released ← (admitRelease study ⟨manifest.measured, 20, 21, []⟩ manifest).toOption
  match selectDate released chosen with
  | .error reason => return .error reason
  | .ok permit =>
    let epoch ← (checkEpoch scope epochDocument {bytes := 65536}).toOption
    let basis ← (checkBasis scope chosen 10 epoch basisDocument
      [primaryCurve, lab, reservoir, systematic, alternateCurve, lab, reservoir, systematic]).toOption
    return (checkDate permit basis raw).map fun readout =>
      readout.materialModes.map (List.map fun mode => (mode.reading, mode.materialBand))

private def verified (raw : Document) : ReplayResult :=
  replay (some raw.measured) (some raw)

private def refusal : ReplayResult → Option DateReadingFailure
  | some (.error reason) => some reason
  | _ => none

private def modesRetained : Bool :=
  match verified (body []) with
  | some (.ok (some modes)) =>
    decide (modes = [(⟨"alternate", alternateCurve.measured, ⟨3, 3⟩⟩, (2940, 2952)),
      (⟨"primary", primaryCurve.measured, ⟨1, 2⟩⟩, (975, 1995))])
  | _ => false

private def absent : Bool :=
  match replay none none with
  | some (.ok none) => true
  | _ => false

#guard modesRetained
#guard absent
#guard refusal (replay none none {control with mechanism := pin "14"}) == some .unregisteredControl
#guard refusal (replay none (some (body []))) == some .unexpectedBody
#guard refusal (replay (some (body []).measured) none) == some .releasedBodyAbsent
#guard refusal (replay (some (body []).measured) (some {(body []) with contents := []})) == some .originalMismatch
#guard refusal (verified (body [("format", .str "geolean-dated-control-reading/2")])) == some .readingRejected
#guard refusal (verified (body [("study", reference (pin "50"))])) == some .roleMismatch
#guard refusal (verified (body [("specimen", reference (pin "50"))])) == some .roleMismatch
#guard refusal (verified (body [("role", .str "hypothesis-tuned")])) == some .roleMismatch
#guard refusal (verified (body [("location", reference (pin "50"))])) == some .roleMismatch
#guard refusal (verified (body [("calibration", reference (pin "50"))])) == some .roleMismatch
#guard refusal (verified (body [("mechanism", reference (pin "50"))])) == some .roleMismatch
#guard refusal (verified (body [("available_at", toJson (16 : ℕ))])) == some .availabilityMismatch
#guard refusal (verified (body [("axis", axis "forward")])) == some .axisMismatch
#guard refusal (verified (body [("modes", .arr #[primary])])) == some .modeMismatch
#guard refusal (verified (body [("modes", .arr #[primary, primary])])) == some .modeMismatch
#guard refusal (verified (body [("modes", .arr #[modeReading "alternate" primaryCurve.measured "3/1" "3/1", primary])])) ==
  some .modeMismatch
#guard refusal (verified (body [("modes", .arr #[modeReading "primary" primaryCurve.measured "2/1" "1/1", alternate])])) ==
  some .intervalRejected

#print axioms DatePermit.independent_time
#print axioms VerifiedDate.registered_mode
#print axioms MaterialMode.material_ordered
#print axioms MaterialMode.material_sound
#print axioms VerifiedDate.materialModes_readings

end GeoLean.DatedControlReadingFixture
