import GeoLean.Validation.DatedControlAxisInvariance
import Lean.Data.Json

namespace GeoLean.DatedControlReadingFixture

open GeoLean.General (SourceIndex)
open GeoLean.General.TemporalTargetSource (Axis)
open GeoLean.Statistics.ChronologyOriginals (RegisteredSample)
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

private def calendarFields (epoch : String) : List (String × Json) :=
  [("convention_id", .str "CE-year/v1"), ("canonical_meaning", .str "years-CE/v1"),
    ("unit", .str "year"), ("direction", .str "forward"), ("epoch_offset", .str epoch)]

private def epochDocument := original "04" (Json.mkObj [
  ("format", .str "geolean-dated-control-epoch-authority/1"),
  ("axes", .arr #[Json.mkObj (axisFields "reverse"), Json.mkObj (calendarFields "0/1")])])

private def axis (direction : String) : Json :=
  Json.mkObj (("source_digest", .str epochDocument.measured.digest) :: axisFields direction)

private def calendarAxis (epoch : String := "0/1") : Json :=
  Json.mkObj (("source_digest", .str epochDocument.measured.digest) :: calendarFields epoch)

private def archiveDocument := original "03" (Json.mkObj [
  ("format", .str "scicert-joint-age-depth-histories/1"),
  ("time_axis", .str "calendar-year-BP1950"), ("depth_axis", .str "metre-positive-down"),
  ("deposition_parameter", .str "shared-age"), ("parameter_range", .arr #[.str "0/1", .str "2/1"]),
  ("histories", .arr #[Json.mkObj [("id", .str "history"),
    ("sections", Json.mkObj [("section", .arr #[Json.mkObj [
      ("depth", .arr #[.str "0/1", .str "2/1"]), ("contact", .str "top"),
      ("start_age", .arr #[.str "2930/1", .str "10/1"]),
      ("end_age", .arr #[.str "2950/1", .str "10/1"])],
      Json.mkObj [("depth", .arr #[.str "2/1", .str "4/1"]), ("contact", .str "hiatus"),
        ("start_age", .arr #[.str "2960/1", .str "15/1"]),
        ("end_age", .arr #[.str "2980/1", .str "15/1"])],
      Json.mkObj [("depth", .arr #[.str "4/1", .str "6/1"]), ("contact", .str "continuous"),
        ("start_age", .arr #[.str "2980/1", .str "15/1"]),
        ("end_age", .arr #[.str "3000/1", .str "15/1"])]])])]])])

private def locationDocument := original "10" (Json.mkObj [
  ("id", .str "anchor"), ("section", .str "section"), ("depth", .str "1/1"),
  ("side", .str "unique"), ("family", .str "event")])

private def scope : StudyScope := ⟨pin "01", pin "02", archiveDocument.measured, "history", epochDocument.measured⟩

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

private def basisModes :=
  #[modeBasis "primary" primaryCurve ("-2/1", "1/1") ("10/1", "20/1") ("-3/1", "4/1"),
    modeBasis "alternate" alternateCurve ("5/1", "6/1") ("50/1", "60/1") ("-7/1", "-6/1")]

private def basisFor (tag name : String) (specimen : SourceIndex) (timeAxis : Json := axis "reverse")
    (modes : Array Json := basisModes) (issuedAt : ℕ := 7) :=
  original tag (Json.mkObj [
  ("format", .str "geolean-dated-control-calibration-basis/1"), ("scope", scopeJson),
  ("control", .str name), ("specimen", reference specimen), ("location", reference locationDocument.measured),
  ("systematic_group", reference (pin "13")), ("axis", timeAxis), ("issued_at", toJson issuedAt),
  ("modes", .arr modes)])

private def basisDocument := basisFor "11" "anchor" (pin "21")

private def control : Control :=
  ⟨"anchor", pin "21", locationDocument.measured, basisDocument.measured, pin "12", pin "13", .independent⟩

private def basisEvidence :=
  [primaryCurve, lab, reservoir, systematic, alternateCurve, lab, reservoir, systematic]

private abbrev BasisResult := Axis × List (String × List SourceIndex × Corrections)

private def calibrationReplay (raw : Document) (evidence : List Document := basisEvidence)
    (epochRaw : Document := epochDocument) : Except CalibrationFailure BasisResult := do
  let epoch ← checkEpoch scope epochRaw {bytes := 65536}
  let checked ← checkBasis scope {control with calibration := raw.measured} 10 epoch raw evidence
  return (checked.decoded.val.timeAxis,
    checked.decoded.val.modes.map fun mode => (mode.name, mode.sources, mode.terms))

private def exactCalibration (raw : Document) (selectedAxis : Axis) : Bool :=
  match calibrationReplay raw with
  | .ok result => decide (result = (selectedAxis,
      [("primary", [primaryCurve.measured, lab.measured, reservoir.measured, systematic.measured],
          ⟨(-2, 1), (10, 20), (-3, 4)⟩),
        ("alternate", [alternateCurve.measured, lab.measured, reservoir.measured, systematic.measured],
          ⟨(5, 6), (50, 60), (-7, -6)⟩)]))
  | .error _ => false

private def calibrationRefusal : Except CalibrationFailure BasisResult → Option CalibrationFailure
  | .ok _ => none
  | .error reason => some reason

#guard exactCalibration basisDocument ⟨"BP1950-kyr/v1", .kiloyear, .reverse, 1950, epochDocument.measured.digest⟩
#guard exactCalibration (basisFor "16" control.name control.specimen calendarAxis)
  ⟨"CE-year/v1", .year, .forward, 0, epochDocument.measured.digest⟩
#guard calibrationRefusal (calibrationReplay basisDocument
  [primaryCurve, reservoir, lab, systematic, alternateCurve, lab, reservoir, systematic]) == some .evidenceMismatch
#guard calibrationRefusal (calibrationReplay basisDocument
  [primaryCurve, lab, reservoir, systematic, primaryCurve, lab, reservoir, systematic]) == some .evidenceMismatch
#guard calibrationRefusal (calibrationReplay (basisFor "16" control.name control.specimen (calendarAxis "1/1"))) ==
  some .unsupportedAxis
#guard calibrationRefusal (calibrationReplay
  (basisFor "16" control.name control.specimen (issuedAt := 11))) == some .lateBasis
#guard calibrationRefusal (calibrationReplay
  (basisFor "16" control.name control.specimen (modes := #[basisModes[0]!, basisModes[0]!]))) ==
  some .invalidAlternatives

private def roleText : DateRole → String
  | .fitting => "fitting"
  | .calibration => "calibration"
  | .independent => "independent"
  | .tuned => "hypothesis-tuned"

private def controlFields (control : Control) : List (String × Json) :=
  [("specimen", reference control.specimen), ("role", .str (roleText control.role)),
    ("location", reference control.location), ("calibration", reference control.calibration),
    ("mechanism", reference control.mechanism)]

private def contactKindText : ContactKind → String
  | .continuous => "continuous"
  | .hiatus => "hiatus"

private def studyFor (controls : List Control) (contacts : List RegisteredContact := [])
    (priorSpecimens : List SourceIndex := []) := original "20" (Json.mkObj [
  ("format", .str "geolean-source-bound-dated-controls/1"), ("scope", scopeJson), ("adopted_at", toJson (10 : ℕ)),
  ("controls", .arr (controls.map (fun control => Json.mkObj ([("id", .str control.name),
    ("systematic_group", reference control.systematicGroup)] ++ controlFields control))).toArray),
  ("contacts", .arr (contacts.map (fun contact => Json.mkObj [("id", .str contact.name),
    ("shallower", reference contact.shallower), ("deeper", reference contact.deeper),
    ("kind", .str (contactKindText contact.kind))])).toArray),
  ("prior_specimens", .arr (priorSpecimens.map reference).toArray), ("prior_readings", .arr #[])])

private def studyDocument (control : Control) := studyFor [control]

private def modeReading (name : String) (curve : SourceIndex) (lo hi : String) : Json :=
  Json.mkObj [("id", .str name), ("curve", reference curve), ("calibrated", interval lo hi)]

private def primary := modeReading "primary" primaryCurve.measured "1/1" "2/1"
private def alternate := modeReading "alternate" alternateCurve.measured "3/1" "3/1"

private def body (changes : List (String × Json) := []) (control : Control := control) (tag : String := "60") : Document :=
  let fields := [("format", Json.str "geolean-dated-control-reading/1"), ("scope", scopeJson),
    ("study", reference (studyDocument control).measured), ("control", .str control.name), ("axis", axis "reverse"),
    ("available_at", toJson (15 : ℕ)), ("modes", .arr #[alternate, primary])] ++ controlFields control
  original tag (Json.mkObj (fields.map (fun (name, value) => (name, (changes.lookup name).getD value))))

private def releaseFor (study : Document) (readings : List (Control × Option SourceIndex)) := original "40" (Json.mkObj [
  ("format", .str "geolean-dated-control-release/1"), ("scope", scopeJson),
  ("study", reference study.measured),
  ("published_at", toJson (20 : ℕ)), ("dates", .arr (readings.map (fun (control, expected) => Json.mkObj [("control", .str control.name),
    ("specimen", reference control.specimen), ("role", .str (roleText control.role)),
    ("reading", (expected.map (fun pin => Json.mkObj [("original", reference pin),
      ("available_at", toJson (15 : ℕ))])).getD .null)])).toArray)])

private def releaseDocument (control : Control) (expected : Option SourceIndex) :=
  releaseFor (studyDocument control) [(control, expected)]

private def permitReads (present : Bool) : Option (Bool × Bool) := do
  let other := {control with name := "other-anchor", specimen := pin "28"}
  let originalStudy := studyFor [control, other]
  let selected : StudySelection := ⟨originalStudy.measured, scope, 10⟩
  let study ← (preflightStudy selected originalStudy {bytes := 65536}).toOption
  let raw := body [("study", reference originalStudy.measured)]
  let expected := if present then some raw.measured else none
  let manifest := releaseFor originalStudy [(other, some (pin "29")), (control, expected)]
  let released ← (admitRelease study ⟨manifest.measured, 20, 21, []⟩ manifest).toOption
  let permit ← (selectDate released control).toOption
  let load (selectedBody : SourceIndex) : StateM (List SourceIndex) (Option Document) := do
    modify (· ++ [selectedBody])
    return if selectedBody = raw.measured then some raw else none
  let (supplied, reads) := (permit.loadBody load).run []
  let epoch ← (checkEpoch scope epochDocument {bytes := 65536}).toOption
  let basis ← (checkBasis scope control 10 epoch basisDocument basisEvidence).toOption
  return ((checkDate permit basis supplied).isOk, decide (reads = expected.toList))

#guard permitReads true == some (true, true)
#guard permitReads false == some (true, true)

private abbrev ReplayResult := Option (Except DateReadingFailure (Option (List (ModeReading × (ℚ × ℚ)))))

private def replayWith {α : Type} (registered chosen : Control) (expected : Option SourceIndex) (raw : Option Document)
    (project : ∀ {selected basis limits selectedReference originalBytes},
      DateReadout selected chosen basis limits selectedReference originalBytes → α) :
    Option (Except DateReadingFailure α) := do
  let originalStudy := studyDocument registered
  let selected : StudySelection := ⟨originalStudy.measured, scope, 10⟩
  let study ← (preflightStudy selected originalStudy {bytes := 65536}).toOption
  let manifest := releaseDocument registered expected
  let released ← (admitRelease study ⟨manifest.measured, 20, 21, []⟩ manifest).toOption
  match selectDate released chosen with
  | .error reason => return .error reason
  | .ok permit =>
    let epoch ← (checkEpoch scope epochDocument {bytes := 65536}).toOption
    let basis ← (checkBasis scope chosen 10 epoch basisDocument
      [primaryCurve, lab, reservoir, systematic, alternateCurve, lab, reservoir, systematic]).toOption
    return (checkDate permit basis raw).map project

private def replay (expected : Option SourceIndex) (raw : Option Document) (chosen : Control := control) :
    ReplayResult :=
  replayWith control chosen expected raw fun readout =>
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

private abbrev CorrectionRow := ModeReading × List SourceIndex × Corrections × (ℚ × ℚ)

private def originalCorrectionRows (raw : Option Document) : Option (Option (List CorrectionRow)) := do
  let checked ← replayWith control control (raw.map Document.measured) raw fun readout =>
    readout.materialModes.map (List.map fun mode =>
      (mode.reading, mode.registered.sources, mode.registered.terms, mode.materialBand))
  checked.toOption

private def correctionRowMatches (row : CorrectionRow) (reading : ModeReading) (terms : Corrections)
    (band : ℚ × ℚ) : Bool :=
  decide (row.1 = reading) &&
  decide (row.2.1 = [reading.curve, lab.measured, reservoir.measured, systematic.measured]) &&
  decide (row.2.2.1 = terms) && decide (row.2.2.2 = band)

#guard (match originalCorrectionRows (some (body [])) with
  | some (some [alternateRow, primaryRow]) =>
      correctionRowMatches alternateRow ⟨"alternate", alternateCurve.measured, ⟨3, 3⟩⟩
        ⟨(5, 6), (50, 60), (-7, -6)⟩ (2940, 2952) &&
      correctionRowMatches primaryRow ⟨"primary", primaryCurve.measured, ⟨1, 2⟩⟩
        ⟨(-2, 1), (10, 20), (-3, 4)⟩ (975, 1995)
  | _ => false)
#guard (match originalCorrectionRows none with
  | some none => true
  | _ => false)

private def materialWitnessRanges (alternateAge primaryAge : ℚ) :
    Option (Option (List (String × (ℚ × ℚ)))) :=
  let raw := body []
  let replayed := replayWith control control (some raw.measured) (some raw) fun readout =>
    readout.materialModes.map (List.map fun mode =>
      let name := mode.reading.name
      let age := if name == "alternate" then alternateAge else primaryAge
      (name, mode.calibration.biasRange age))
  replayed.bind Except.toOption

#guard decide (materialWitnessRanges 2946 1990 =
  some (some [("alternate", (-7, -6)), ("primary", (-3, 2))]))
#guard decide (materialWitnessRanges 2940 975 =
  some (some [("alternate", (-6, -6)), ("primary", (4, 4))]))
#guard decide (materialWitnessRanges 2952 1995 =
  some (some [("alternate", (-7, -7)), ("primary", (-3, -3))]))
#guard decide (materialWitnessRanges 2953 1996 =
  some (some [("alternate", (-7, -8)), ("primary", (-3, -4))]))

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

private def warrant := original "71" (.str "mechanism warrant")
private def younger := original "72" (.str "younger source horizon")
private def older := original "73" (.str "older source horizon")
private def excluded := original "74" (.str "incompatible source horizon")

private def component (source : Document) (lo hi : String) : Json :=
  Json.mkObj [("original", reference source.measured), ("material_age_years", interval lo hi), ("mass", .str "1/3")]

private def mixedComponents : Array Json :=
  #[component younger "980/1" "990/1", component older "2951/1" "2960/1", component excluded "2000/1" "2200/1"]

private def touchingComponents : Array Json :=
  #[component older "2952/1" "2960/1", component younger "975/1" "2940/1", component excluded "2000/1" "2200/1"]

private def disjointComponents : Array Json :=
  #[component younger "100/1" "200/1", component older "3000/1" "3100/1", component excluded "2000/1" "2200/1"]

private def mechanismOriginal (kind : String) (extra : List (String × Json))
    (specimen : SourceIndex := control.specimen) (name : String := control.name) (tag : String := "75")
    (location : SourceIndex := control.location) (issuedAt : ℕ := 8) : Document :=
  original tag (Json.mkObj [("format", .str "geolean-dated-control-mechanism/1"), ("scope", scopeJson),
    ("control", .str name), ("specimen", reference specimen), ("location", reference location),
    ("issued_at", toJson issuedAt), ("age_basis", .str "calendar-year-BP1950"),
    ("mechanism", Json.mkObj ([("kind", .str kind), ("warrant", reference warrant.measured)] ++ extra))])

private abbrev ModeResult := String × AgeConstraint × Option (List SourceIndex)

private def mechanismReplay (mechanism : Document) (evidence : List Document) (present : Bool := true)
    (constraintFor : ∀ {basis selectedMechanism}, DepositionMode basis selectedMechanism → AgeConstraint :=
      DepositionMode.constraint) :
    Option (Except MechanismFailure (Option (List ModeResult))) := do
  let selectedControl := {control with mechanism := mechanism.measured}
  let raw := if present then some (body [] selectedControl) else none
  let result ← replayWith selectedControl selectedControl (raw.map Document.measured) raw
    fun {selected _ _ _ _} readout => do
      let checked ← checkMechanism selected.scope selectedControl selected.adoptedAt mechanism evidence {bytes := 65536}
      return (readout.depositionModes checked).map (List.map fun mode =>
        (mode.material.reading.name, constraintFor mode, mode.compatibleSources.map (List.map SourceComponent.origin)))
  result.toOption

private def mechanismMatches (actual : Option (Except MechanismFailure (Option (List ModeResult))))
    (expected : Except MechanismFailure (Option (List ModeResult))) : Bool :=
  match actual, expected with
  | some (.ok actualModes), .ok expectedModes => decide (actualModes = expectedModes)
  | some (.error actualReason), .error expectedReason => decide (actualReason = expectedReason)
  | _, _ => false

#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "in-situ" []) [warrant])
  (.ok (some [("alternate", .bounded (2940, 2952), none), ("primary", .bounded (975, 1995), none)]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "reworked" [("lead_years", interval "10/1" "25/1")]) [warrant])
  (.ok (some [("alternate", .bounded (2915, 2942), none), ("primary", .bounded (950, 1985), none)]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "reworked" [("lead_years", .null)]) [warrant])
  (.ok (some [("alternate", .atMost 2952, none), ("primary", .atMost 1995, none)]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "mixed" [("components", .arr mixedComponents)]) [warrant, younger, older, excluded])
  (.ok (some [("alternate", .unresolved, some [older.measured]), ("primary", .unresolved, some [younger.measured])]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "mixed" [("components", .arr touchingComponents)]) [warrant, older, younger, excluded])
  (.ok (some [("alternate", .unresolved, some [older.measured, younger.measured]),
    ("primary", .unresolved, some [younger.measured])]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "mixed" [("components", .arr disjointComponents)]) [warrant, younger, older, excluded])
  (.ok (some [("alternate", .unresolved, some []), ("primary", .unresolved, some [])]))

-- Use each decoded material band as its own in-situ reference to check the projection arithmetic.
private def gapConstraint {basis mechanism} (mode : DepositionMode basis mechanism) : AgeConstraint :=
  mode.gapToInSituConstraint (referenceWarrant := warrant.measured) ⟨mode.material⟩

#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "in-situ" []) [warrant] (constraintFor := gapConstraint))
  (.ok (some [("alternate", .bounded (-11, 11), none), ("primary", .bounded (-1013, 1013), none)]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "reworked" [("lead_years", interval "10/1" "25/1")]) [warrant]
    (constraintFor := gapConstraint))
  (.ok (some [("alternate", .bounded (-36, 1), none), ("primary", .bounded (-1038, 1003), none)]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "reworked" [("lead_years", .null)]) [warrant] (constraintFor := gapConstraint))
  (.ok (some [("alternate", .atMost 11, none), ("primary", .atMost 1013, none)]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "mixed" [("components", .arr mixedComponents)]) [warrant, younger, older, excluded]
    (constraintFor := gapConstraint))
  (.ok (some [("alternate", .unresolved, some [older.measured]), ("primary", .unresolved, some [younger.measured])]))
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "in-situ" []) [warrant] false)
  (.ok none)
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "mixed" [("components", .arr mixedComponents)]) [warrant, older, younger, excluded])
  (.error .evidenceMismatch)
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "in-situ" [] (pin "76")) [warrant])
  (.error .roleMismatch)
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "in-situ" [] (name := "other-control")) [warrant])
  (.error .roleMismatch)
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "in-situ" [] (location := pin "76")) [warrant])
  (.error .roleMismatch)
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "in-situ" [] (issuedAt := 11)) [warrant])
  (.error .lateMechanism)
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "reworked" [("lead_years", interval "-1/1" "2/1")]) [warrant])
  (.error .physicalBoundsRejected)
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "mixed" [("components", .arr #[mixedComponents[0]!, mixedComponents[0]!,
    mixedComponents[1]!])]) [warrant, younger, younger, older])
  (.error .physicalBoundsRejected)
#guard mechanismMatches
  (mechanismReplay (mechanismOriginal "mixed" [("components", .arr mixedComponents)]) [warrant, younger, excluded])
  (.error .evidenceMismatch)

private abbrev HorizonResult := Option (List (String × HorizonDecision))

private def horizonReplay (mechanism : Document) (evidence : List Document) (present : Bool := true) :
    Option HorizonResult := do
  let selectedControl := {control with mechanism := mechanism.measured}
  let raw := if present then some (body [] selectedControl) else none
  let result ← replayWith selectedControl selectedControl (raw.map Document.measured) raw
    fun {selected _ _ _ _} readout => do
      let adopted ← (checkMechanism selected.scope selectedControl selected.adoptedAt
        mechanism evidence {bytes := 65536}).toOption
      let horizon ← (checkHorizon selected.scope selectedControl.location archiveDocument locationDocument).toOption
      return (readout.compareHorizon adopted horizon).map
        (List.map fun (mode, decision) => (mode.material.reading.name, decision))
  result.toOption.join

#guard decide (horizonReplay (mechanismOriginal "in-situ" []) [warrant] =
  some (some [("alternate", .possible (0, 6 / 5)), ("primary", .adverse)]))
#guard decide (horizonReplay (mechanismOriginal "reworked" [("lead_years", interval "10/1" "25/1")]) [warrant] =
  some (some [("alternate", .possible (0, 1 / 5)), ("primary", .adverse)]))
#guard decide (horizonReplay (mechanismOriginal "mixed" [("components", .arr mixedComponents)])
  [warrant, younger, older, excluded] =
  some (some [("alternate", .unresolved), ("primary", .unresolved)]))
#guard decide (horizonReplay (mechanismOriginal "in-situ" []) [warrant] false = some none)
#guard decide ((AgeConstraint.bounded (3, 5)).compareHorizon (7, -2) (0, 3) = .possible (1, 2))
#guard decide ((AgeConstraint.bounded (3, 3)).compareHorizon (1, 2) (0, 1) = .possible (1, 1))
#guard decide ((AgeConstraint.atMost 3).compareHorizon (3, 0) (0, 1) = .possible (0, 1))
#guard decide ((AgeConstraint.atMost 3).compareHorizon (4, 0) (0, 1) = .adverse)

private abbrev BiasResult := Option (Option (List (String × Option (ℚ × ℚ))))

private def biasReplay (mechanism : Document) (evidence : List Document) (parameter : ℚ)
    (present : Bool := true) : Option BiasResult := do
  let selectedControl := {control with mechanism := mechanism.measured}
  let raw := if present then some (body [] selectedControl) else none
  let result ← replayWith selectedControl selectedControl (raw.map Document.measured) raw
    fun {selected _ _ _ _} readout => do
      let adopted ← (checkMechanism selected.scope selectedControl selected.adoptedAt
        mechanism evidence {bytes := 65536}).toOption
      let horizon ← (checkHorizon selected.scope selectedControl.location archiveDocument locationDocument).toOption
      return (readout.horizonBiasRanges adopted horizon parameter).map (Option.map
        (List.map fun (mode, range) => (mode.material.reading.name, range)))
  result.toOption.join

#guard biasReplay (mechanismOriginal "in-situ" []) [warrant] 0 ==
  some (some (some [("alternate", some (-6, -6)), ("primary", some (-3, -948))]))
#guard biasReplay (mechanismOriginal "reworked" [("lead_years", interval "0/1" "1/1")]) [warrant] 0 ==
  some (some (some [("alternate", some (-7, -6)), ("primary", some (-3, -948))]))
#guard biasReplay (mechanismOriginal "mixed" [("components", .arr mixedComponents)])
  [warrant, younger, older, excluded] 0 == some (some (some [("alternate", none), ("primary", none)]))
#guard biasReplay (mechanismOriginal "in-situ" []) [warrant] 3 == some none
#guard biasReplay (mechanismOriginal "in-situ" []) [warrant] 0 false == some (some none)
#guard biasReplay (mechanismOriginal "reworked" [("lead_years", .null)]) [warrant] 0 ==
  some (some (some [("alternate", some (-7, -6)), ("primary", some (1, 0))]))
#guard biasReplay (mechanismOriginal "reworked" [("lead_years", .null)]) [warrant] (6 / 5) ==
  some (some (some [("alternate", some (-7, -7)), ("primary", some (1, 0))]))
#guard biasReplay (mechanismOriginal "reworked" [("lead_years", .null)]) [warrant] 2 ==
  some (some (some [("alternate", some (1, 0)), ("primary", some (1, 0))]))

private inductive GroupResult
  | checked (role : DateRole) (decision : GroupDecision)
  | rowRejected (reason : GroupRowFailure)
  | groupRejected (reason : GroupFailure)
  | alternatives (choices : List (DateRole × Option (String × SourceIndex)))
  deriving DecidableEq

private def groupReplay (mechanism : Document) (evidence : List Document)
    (selection : Option (String × SourceIndex)) (present : Bool := true) (parameter : ℚ := 0)
    (count : ℕ := 1) (group : SourceIndex := control.systematicGroup) (allModes : Bool := false) :
    Option GroupResult := do
  let selectedControl := {control with mechanism := mechanism.measured}
  let originalStudy := studyDocument selectedControl
  let selected : StudySelection := ⟨originalStudy.measured, scope, 10⟩
  let study ← (preflightStudy selected originalStudy {bytes := 65536}).toOption
  let raw := if present then some (body [] selectedControl) else none
  let manifest := releaseDocument selectedControl (raw.map Document.measured)
  let release ← (admitRelease study ⟨manifest.measured, 20, 21, []⟩ manifest).toOption
  let permit ← (selectDate release selectedControl).toOption
  let epoch ← (checkEpoch scope epochDocument {bytes := 65536}).toOption
  let basis ← (checkBasis scope selectedControl 10 epoch basisDocument
    [primaryCurve, lab, reservoir, systematic, alternateCurve, lab, reservoir, systematic]).toOption
  let reading ← (checkDate permit basis raw).toOption
  let adopted ← (checkMechanism scope selectedControl 10 mechanism evidence {bytes := 65536}).toOption
  let horizon ← (checkHorizon scope selectedControl.location archiveDocument locationDocument).toOption
  if allModes then
    let domain := horizon.projected.parameterSupport
    if supported : domain.1 ≤ parameter ∧ parameter ≤ domain.2 then
      let choices := reading.groupAlternatives permit basis rfl adopted horizon parameter supported
      return .alternatives (choices.map fun row => (row.control.role, row.modeIdentity))
    else return .rowRejected .outsideArchive
  match selectGroupRow permit basis reading rfl adopted horizon parameter selection with
  | .error reason => return .rowRejected reason
  | .ok row =>
    match checkGroup group (List.replicate count row) with
    | .error reason => return .groupRejected reason
    | .ok checked => return .checked row.control.role checked.decision

private def alternateIdentity := some ("alternate", alternateCurve.measured)
private def primaryIdentity := some ("primary", primaryCurve.measured)
private def inSituOriginal := mechanismOriginal "in-situ" []

#guard decide (groupReplay inSituOriginal [warrant] alternateIdentity =
  some (.checked .independent (.possible (-6, -6))))
#guard decide (groupReplay inSituOriginal [warrant] primaryIdentity =
  some (.checked .independent (.adverse (-3, -948))))
#guard decide (groupReplay inSituOriginal [warrant] none false = some (.checked .independent (.incomplete none)))
#guard decide (groupReplay (mechanismOriginal "mixed" [("components", .arr mixedComponents)])
  [warrant, younger, older, excluded] alternateIdentity = some (.checked .independent (.incomplete none)))
#guard decide (groupReplay inSituOriginal [warrant] (some ("alternate", primaryCurve.measured)) =
  some (.rowRejected .unregisteredMode))
#guard decide (groupReplay inSituOriginal [warrant] alternateIdentity false =
  some (.rowRejected .unexpectedMode))
#guard decide (groupReplay inSituOriginal [warrant] none = some (.rowRejected .missingMode))
#guard decide (groupReplay inSituOriginal [warrant] alternateIdentity true 3 =
  some (.rowRejected .outsideArchive))
#guard decide (groupReplay inSituOriginal [warrant] alternateIdentity true 0 2 =
  some (.groupRejected .rosterMismatch))
#guard decide (groupReplay inSituOriginal [warrant] alternateIdentity true 0 1 (pin "90") =
  some (.groupRejected .rosterMismatch))
#guard decide (groupReplay inSituOriginal [warrant] alternateIdentity true 0 0 = some (.groupRejected .absentGroup))
#guard decide (intersectRanges [(-7, -6), (-6, -4), (-8, -3)] = some (-6, -6))
#guard decide (intersectRanges [(-7, -6), (-5, -4)] = some (-5, -6))
#guard decide (groupReplay inSituOriginal [warrant] none (allModes := true) =
  some (.alternatives [(.independent, alternateIdentity), (.independent, primaryIdentity)]))
#guard decide (groupReplay inSituOriginal [warrant] none false (allModes := true) =
  some (.alternatives [(.independent, none)]))
#guard decide (groupReplay inSituOriginal [warrant] none true 3 (allModes := true) =
  some (.rowRejected .outsideArchive))

private def controlOriginals (control : Control) (basis mechanism : Document) (reading : Option Document) :
    DatedControlOriginals :=
  ⟨control.name, basis, [primaryCurve, lab, reservoir, systematic, alternateCurve, lab, reservoir, systematic],
    mechanism, [warrant], locationDocument, reading⟩

private inductive CombinationResult
  | checked (branches : List (List (Option (String × SourceIndex)) × GroupDecision))
  | rejected (reason : GroupCombinationFailure)
  | replayRejected (reason : DatedGroupReplayFailure)
  | possible (choices : List (Option (String × SourceIndex))) (bias : ℚ)
  | adverse
  | incomplete
  | independentBranches (branches : List (List DateRole × Option GroupDecision × GroupDecision))
  | contactGaps (gaps : List (String × ℚ))
  deriving DecidableEq

private inductive ChangedInput
  | none
  | calibrationAlias
  | foreignEpoch
  | wrongBasis
  | missingReleasedBody
  | missingContact
  | reorderedContacts
  | swappedContactSides
  | hiddenHiatus
  | unregisteredEpoch

private def contactLocation (tag name depth side : String) : Document := original tag (Json.mkObj [
  ("id", .str name), ("section", .str "section"), ("depth", .str depth), ("side", .str side), ("family", .str "event")])

private def hiatusInput : ContactOriginals :=
  ⟨"hiatus", contactLocation "80" "hiatus-upper" "2/1" "shallower", contactLocation "81" "hiatus-lower" "2/1" "deeper"⟩

private def continuousInput : ContactOriginals :=
  ⟨"continuity", contactLocation "82" "continuity-upper" "4/1" "shallower",
    contactLocation "83" "continuity-lower" "4/1" "deeper"⟩

private def registeredSample (location : Document) : Option RegisteredSample :=
  (checkHorizon scope location.measured archiveDocument location).toOption.map CheckedHorizon.projected

#guard decide (registeredSample locationDocument =
  some ⟨⟨"anchor", "section", 1, "unique", "event"⟩, (0, 2), "top", "shared-age", (0, 2), (2940, 10)⟩)
#guard decide (registeredSample hiatusInput.shallower =
  some ⟨⟨"hiatus-upper", "section", 2, "shallower", "event"⟩, (0, 2), "top", "shared-age", (0, 2), (2950, 10)⟩)
#guard decide (registeredSample hiatusInput.deeper =
  some ⟨⟨"hiatus-lower", "section", 2, "deeper", "event"⟩, (2, 4), "hiatus", "shared-age", (0, 2), (2960, 15)⟩)
#guard (match checkHorizon scope hiatusInput.shallower.measured archiveDocument hiatusInput.deeper with
  | .error .originalMismatch => true
  | _ => false)
#guard (match registeredSample (contactLocation "84" "unsided-hiatus" "2/1" "unique") with
  | none => true
  | some _ => false)

private def registerContact (originals : ContactOriginals) (kind : ContactKind) : RegisteredContact :=
  ⟨originals.name, originals.shallower.measured, originals.deeper.measured, kind⟩

private def studyContactRoster :=
  [registerContact hiatusInput .hiatus, registerContact continuousInput .continuous]

private def studyControlRoster : List Control :=
  [control, {control with name := "fit", specimen := pin "91", role := .fitting},
    {control with name := "calibration", specimen := pin "92", role := .calibration},
    {control with name := "tuned", specimen := pin "93", role := .tuned}]

private def checkedStudy (raw : Document) :=
  preflightStudy ⟨raw.measured, scope, 10⟩ raw {bytes := 65536}

#guard (match checkedStudy (studyFor studyControlRoster studyContactRoster [pin "94"]) with
  | .ok checked => decide (checked.decoded.val.controls = studyControlRoster ∧
      checked.decoded.val.contacts = studyContactRoster ∧
      checked.decoded.val.independentSpecimens = [control.specimen] ∧
      checked.decoded.val.exposedSpecimens = [pin "91", pin "92", pin "93", pin "94"])
  | .error _ => false)

private def rejectsStudyPartition (raw : Document) : Bool :=
  match checkedStudy raw with
  | .error .partitionRejected => true
  | _ => false

#guard [DateRole.fitting, .calibration, .tuned].all fun role =>
  rejectsStudyPartition (studyFor [control, {control with name := "exposed", role := role}] studyContactRoster)
#guard rejectsStudyPartition (studyFor studyControlRoster studyContactRoster [control.specimen])
#guard rejectsStudyPartition (studyFor studyControlRoster (studyContactRoster ++ studyContactRoster))

private def combinationReplay (cap : ℕ) (secondPresent : Bool := true) (reverse : Bool := false)
    (omitSecond : Bool := false) (summarize : Bool := false) (parameter : ℚ := 0)
    (firstRole : DateRole := .independent) (secondRole : DateRole := .independent) (independentOnly : Bool := false)
    (changed : ChangedInput := .none) (showContacts : Bool := false) (calendar : Bool := false) :
    Option CombinationResult := do
  let timeAxis := if calendar then
      match changed with | .unregisteredEpoch => calendarAxis "1/1" | _ => calendarAxis
    else axis "reverse"
  let firstBasis := if calendar then basisFor "16" control.name control.specimen timeAxis else basisDocument
  let first := { control with
    calibration := firstBasis.measured
    mechanism := inSituOriginal.measured
    role := firstRole }
  let secondSpecimen := pin "22"
  let secondBasis := basisFor (if calendar then "17" else "15") "second-anchor" secondSpecimen timeAxis
  let secondMechanism := mechanismOriginal "in-situ" [] secondSpecimen "second-anchor" "76"
  let second := { control with
    name := "second-anchor"
    specimen := secondSpecimen
    calibration := secondBasis.measured
    mechanism := secondMechanism.measured
    role := secondRole }
  let hiatusKind := match changed with | .hiddenHiatus => ContactKind.continuous | _ => .hiatus
  let originalStudy := studyFor [first, second]
    [registerContact hiatusInput hiatusKind, registerContact continuousInput .continuous]
  let selected : StudySelection := ⟨originalStudy.measured, scope, 10⟩
  let firstMode := if calendar then modeReading "primary" primaryCurve.measured "-50/1" "950/1" else primary
  let secondMode := if calendar then modeReading "alternate" alternateCurve.measured "-1050/1" "-1050/1" else alternate
  let commonFields := [("study", reference originalStudy.measured), ("axis", timeAxis)]
  let firstRaw := body (("modes", .arr #[secondMode, firstMode]) :: commonFields) first (if calendar then "62" else "60")
  let secondRaw := if secondPresent then some (body
    (("modes", .arr #[firstMode, secondMode]) :: commonFields) second (if calendar then "63" else "61")) else none
  let manifest := releaseFor originalStudy [(first, some firstRaw.measured), (second, secondRaw.map Document.measured)]
  let firstInputs := controlOriginals first firstBasis inSituOriginal (some firstRaw)
  let firstInputs := match changed with
    | .calibrationAlias => {firstInputs with calibrationEvidence := firstRaw :: firstInputs.calibrationEvidence}
    | .wrongBasis => {firstInputs with basis := secondBasis}
    | .missingReleasedBody => {firstInputs with reading := none}
    | _ => firstInputs
  let secondInputs := controlOriginals second secondBasis secondMechanism secondRaw
  let inputs := if omitSecond then [firstInputs] else if reverse then [secondInputs, firstInputs]
    else [firstInputs, secondInputs]
  let epoch := match changed with
    | .foreignEpoch => original "42" (.str "foreign epoch")
    | _ => epochDocument
  let contacts := match changed with
    | .missingContact => [hiatusInput]
    | .reorderedContacts => [continuousInput, hiatusInput]
    | .swappedContactSides =>
      [{hiatusInput with shallower := hiatusInput.deeper, deeper := hiatusInput.shallower}, continuousInput]
    | _ => [hiatusInput, continuousInput]
  let originals : DatedGroupOriginals := ⟨originalStudy, manifest, epoch, archiveDocument, inputs, contacts⟩
  match replayDatedGroup selected ⟨manifest.measured, 20, 21, []⟩ originals {bytes := 65536}
      control.systematicGroup parameter cap with
  | .error (.combinations reason) => return .rejected reason
  | .error reason => return .replayRejected reason
  | .ok replayed =>
    let checked := replayed.combinations
    if showContacts then
      return .contactGaps (replayed.contacts.results.map fun contact => (contact.registered.name, contact.gapYears))
    else if independentOnly then
      return .independentBranches (checked.independentDecisions.map fun (branch, independent) =>
        (branch.rows.map (fun row => row.control.role), independent, branch.decision))
    else if summarize then
      match checked.assessment with
      | .possible branch bias => return .possible (branch.rows.map GroupRow.modeIdentity) bias
      | .adverse => return .adverse
      | .incomplete => return .incomplete
    else
      return .checked (checked.branches.map fun branch => (branch.rows.map GroupRow.modeIdentity, branch.decision))

#guard decide (combinationReplay 4 = some (.checked [
  ([alternateIdentity, primaryIdentity], .adverse (-3, -948)),
  ([alternateIdentity, alternateIdentity], .possible (-6, -6)),
  ([primaryIdentity, primaryIdentity], .adverse (-3, -948)),
  ([primaryIdentity, alternateIdentity], .adverse (-3, -948))]))
#guard decide (combinationReplay 3 = some (.rejected (.branchLimit 4 3)))
#guard decide (combinationReplay 4 (reverse := true) = some (.replayRejected .inputRosterMismatch))
#guard decide (combinationReplay 4 (omitSecond := true) = some (.replayRejected .inputRosterMismatch))
#guard decide (combinationReplay 2 false = some (.checked [
  ([alternateIdentity, none], .incomplete (some (-6, -6))),
  ([primaryIdentity, none], .adverse (-3, -948))]))
#guard decide (combinationReplay 4 (summarize := true) = some (.possible [alternateIdentity, alternateIdentity] (-6)))
#guard decide (combinationReplay 4 (summarize := true) (parameter := 2) = some .adverse)
#guard decide (combinationReplay 2 false (summarize := true) = some .incomplete)
#guard decide (combinationReplay 3 (summarize := true) = some (.rejected (.branchLimit 4 3)))
#guard decide (combinationReplay 4 (secondRole := .tuned) (independentOnly := true) = some (.independentBranches [
  ([.independent, .tuned], some (.possible (-6, -6)), .adverse (-3, -948)),
  ([.independent, .tuned], some (.possible (-6, -6)), .possible (-6, -6)),
  ([.independent, .tuned], some (.adverse (-3, -948)), .adverse (-3, -948)),
  ([.independent, .tuned], some (.adverse (-3, -948)), .adverse (-3, -948))]))
#guard decide (combinationReplay 4 (firstRole := .fitting) (secondRole := .calibration) (independentOnly := true) =
  some (.independentBranches [
    ([.fitting, .calibration], none, .adverse (-3, -948)),
    ([.fitting, .calibration], none, .possible (-6, -6)),
    ([.fitting, .calibration], none, .adverse (-3, -948)),
    ([.fitting, .calibration], none, .adverse (-3, -948))]))
#guard decide (combinationReplay 2 false (firstRole := .fitting) (independentOnly := true) =
  some (.independentBranches [
    ([.fitting, .independent], some (.incomplete none), .incomplete (some (-6, -6))),
    ([.fitting, .independent], some (.incomplete none), .adverse (-3, -948))]))
#guard decide (combinationReplay 4 (changed := .calibrationAlias) = some (.replayRejected .independentEvidenceAlias))
#guard decide (combinationReplay 4 (changed := .foreignEpoch) = some (.replayRejected (.epoch .epochMismatch)))
#guard decide (combinationReplay 4 (changed := .wrongBasis) =
  some (.replayRejected (.control "anchor" (.calibration .originalMismatch))))
#guard decide (combinationReplay 4 (changed := .missingReleasedBody) =
  some (.replayRejected (.control "anchor" (.reading .releasedBodyAbsent))))
#guard decide (combinationReplay 4 (parameter := 3) =
  some (.replayRejected (.contacts (.outsideArchive "hiatus"))))
#guard decide (combinationReplay 4 (parameter := 0) (showContacts := true) =
  some (.contactGaps [("hiatus", 10), ("continuity", 0)]))
#guard decide (combinationReplay 4 (parameter := 1) (showContacts := true) =
  some (.contactGaps [("hiatus", 15), ("continuity", 0)]))
#guard decide (combinationReplay 4 (parameter := 2) (showContacts := true) =
  some (.contactGaps [("hiatus", 20), ("continuity", 0)]))
#guard decide (combinationReplay 4 (changed := .missingContact) =
  some (.replayRejected (.contacts .rosterMismatch)))
#guard decide (combinationReplay 4 (changed := .reorderedContacts) =
  some (.replayRejected (.contacts (.wrongName "hiatus" "continuity"))))
#guard decide (combinationReplay 4 (changed := .swappedContactSides) =
  some (.replayRejected (.contacts (.horizon "hiatus" .originalMismatch))))
#guard decide (combinationReplay 4 (changed := .hiddenHiatus) =
  some (.replayRejected (.contacts (.horizon "hiatus" .gapMismatch))))
#guard decide (combinationReplay 4 (calendar := true) = combinationReplay 4)
#guard decide (combinationReplay 4 (calendar := true) (summarize := true) =
  some (.possible [alternateIdentity, alternateIdentity] (-6)))
#guard decide (combinationReplay 4 (calendar := true) (parameter := 1) (showContacts := true) =
  some (.contactGaps [("hiatus", 15), ("continuity", 0)]))
#guard decide (combinationReplay 4 (calendar := true) (changed := .unregisteredEpoch) =
  some (.replayRejected (.control "anchor" (.calibration .unsupportedAxis))))

#print axioms CheckedStudy.independent_separation
#print axioms CheckedBasis.evidence_matches
#print axioms CheckedMechanism.original_components
#print axioms DatePermit.independent_time
#print axioms VerifiedDate.registered_mode
#print axioms MaterialMode.material_ordered
#print axioms MaterialMode.material_sound
#print axioms MaterialMode.biasRange_iff
#print axioms VerifiedDate.projectMode_reading
#print axioms VerifiedDate.materialModes_readings
#print axioms DateReadout.depositionModes_material
#print axioms DepositionMode.deposition_sound
#print axioms DepositionMode.gapToInSitu_sound
#print axioms DepositionMode.mixed_sources_exact
#print axioms DepositionMode.mixed_sources_adverse
#print axioms GeoLean.Statistics.ChronologyOriginals.sampleRegisteredArchive_projects
#print axioms CheckedHorizon.coefficients_exact
#print axioms AgeConstraint.parameterSupport_exact
#print axioms AgeConstraint.compareHorizon_exact
#print axioms mem_sumBand
#print axioms Calibration.biasRangeWithLead_exact
#print axioms DepositionMode.horizonBiasRange_exact
#print axioms MaterialMode.impliedLead_exact
#print axioms GroupRow.range_exact
#print axioms intersectRanges_exact
#print axioms CheckedGroup.overlap_exact
#print axioms CheckedGroup.possible_sound
#print axioms CheckedGroup.adverse_sound
#print axioms DateReadout.groupAlternatives_identities
#print axioms DateReadout.groupAlternatives_control
#print axioms DateReadout.modeIdentities_nonempty
#print axioms ControlChoices.rows_nonempty
#print axioms choiceProduct_mem
#print axioms choiceProduct_count
#print axioms CheckedGroupCombinations.branches_exact
#print axioms CheckedGroupCombinations.branches_bounded
#print axioms CheckedGroupCombinations.branches_nonempty
#print axioms CheckedGroupCombinations.assessment_possible
#print axioms CheckedGroupCombinations.assessment_adverse
#print axioms CheckedGroupCombinations.assessment_incomplete
#print axioms GroupRow.independent_reference_time
#print axioms CheckedGroup.independentRows_exact
#print axioms CheckedGroup.mem_independentRows
#print axioms CheckedGroup.independentDecision_absent
#print axioms CheckedGroup.independentDecision_possible
#print axioms CheckedGroup.independentDecision_adverse
#print axioms ReplayedDatedGroup.independent_sources_disjoint
#print axioms ReplayedDatedGroup.original_branch_roster
#print axioms Contact.gap_sound
#print axioms CheckedContactAt.gap_exact
#print axioms CheckedContactAt.hiatus_at
#print axioms CheckedContactAt.continuous_at
#print axioms ageBand_invariant
#print axioms Calibration.materialBand_invariant
#print axioms Calibration.biasRangeWithLead_invariant

end GeoLean.DatedControlReadingFixture
