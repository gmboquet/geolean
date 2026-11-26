import GeoLean.Validation.DatedControlRelease
import Lean.Data.Json

namespace GeoLean.DatedControlReleaseFixture

open GeoLean.General (SourceIndex)
open GeoLean.Validation.DatedControls
open GeoLean.Validation.SharedBiasOriginals (Document)
open Lean (Json toJson)

-- Synthetic host-measured identities. The fixture supplies public manifests only.
private def pin (tag : String) : SourceIndex :=
  ⟨"sha256:" ++ "00000000000000000000000000000000000000000000000000000000000000" ++ tag, 1⟩

private def reference (source : SourceIndex) : Json :=
  Json.mkObj [("sha256", .str source.digest), ("bytes", toJson source.bytes)]

private def original (tag : String) (value : Json) : Document :=
  let bytes := value.compress.toUTF8.data.toList
  ⟨bytes, {(pin tag) with bytes := bytes.length}⟩

private def scope : StudyScope := ⟨pin "01", pin "02", pin "03", "history", pin "04"⟩

private def scopeJson (selected : StudyScope := scope) : Json :=
  Json.mkObj [("hypothesis", reference selected.hypothesis), ("protocol", reference selected.protocol),
    ("archive", reference selected.archive), ("history", .str selected.history),
    ("epoch_authority", reference selected.epochAuthority)]

private def control (name tag role : String) : Json :=
  Json.mkObj [("id", .str name), ("specimen", reference (pin tag)),
    ("location", reference (pin "10")), ("calibration", reference (pin "11")),
    ("mechanism", reference (pin "12")), ("systematic_group", reference (pin "13")), ("role", .str role)]

private def studyDocument : Document := original "20" (Json.mkObj [
  ("format", .str "geolean-source-bound-dated-controls/1"), ("scope", scopeJson), ("adopted_at", toJson (10 : ℕ)),
  ("controls", .arr #[control "fit" "21" "fitting", control "tuned" "22" "hypothesis-tuned",
    control "blind" "23" "independent", control "reserve" "24" "independent"]),
  ("contacts", .arr #[Json.mkObj [("id", .str "reserved-contact"), ("shallower", reference (pin "15")),
    ("deeper", reference (pin "16")), ("kind", .str "hiatus")]]),
  ("prior_specimens", .arr #[reference (pin "25")]),
  ("prior_readings", .arr #[reference (pin "26")])])

private def reading (source : SourceIndex) (time : ℕ) : Json :=
  Json.mkObj [("original", reference source), ("available_at", toJson time)]

private def date (name specimen role : String) (source : Json) : Json :=
  Json.mkObj [("control", .str name), ("specimen", reference (pin specimen)), ("role", .str role), ("reading", source)]

private def tuned := date "tuned" "22" "hypothesis-tuned" (reading (pin "30") 5)
private def fit := date "fit" "21" "fitting" (reading (pin "30") 5)
private def blind (source : SourceIndex) (availableAt : ℕ) :=
  date "blind" "23" "independent" (reading source availableAt)
private def reserve := date "reserve" "24" "independent" .null
private def validDates := #[tuned, reserve, blind (pin "31") 15, fit]

private def publication (dates : Array Json) (study : SourceIndex) (selected : StudyScope) :
    Document := original "40" (Json.mkObj [
  ("format", .str "geolean-dated-control-release/1"), ("scope", scopeJson selected),
  ("study", reference study), ("published_at", toJson (20 : ℕ)), ("dates", .arr dates)])

private def replay (dates : Array Json) (study := studyDocument.measured) (publishedAt := 20)
    (reviewedAt := 21) (publicEvidence : List SourceIndex := []) (approvedManifest : Option SourceIndex := none)
    (releaseScope : StudyScope := scope) :
    Option (Except ReleaseFailure Release) := do
  let selected : StudySelection := ⟨studyDocument.measured, scope, 10⟩
  let admitted ← (preflightStudy selected studyDocument {bytes := 65536}).toOption
  let manifest := publication dates study releaseScope
  let observed : ReleaseSelection := ⟨approvedManifest.getD manifest.measured, publishedAt, reviewedAt, publicEvidence⟩
  return (admitRelease admitted observed manifest).map (fun checked => checked.decoded.val)

private def retainedRoles : Bool := Id.run do
  let some (.ok admitted) := replay validDates | return false
  return decide (admitted.independentSources = [pin "31"] ∧ admitted.diagnosticSources = [pin "30", pin "30"] ∧
    (admitted.dates.map (fun row => (row.control, row.role, row.original))) =
      [("tuned", .tuned, some (pin "30")), ("reserve", .independent, none),
        ("blind", .independent, some (pin "31")), ("fit", .fitting, some (pin "30"))])

private def refusal : Option (Except ReleaseFailure Release) → Option ReleaseFailure
  | some (.error reason) => some reason
  | _ => none

#guard retainedRoles
#guard refusal (replay validDates (approvedManifest := some (pin "40"))) == some .originalMismatch
#guard refusal (replay validDates (study := pin "41")) == some .contextMismatch
#guard refusal (replay validDates (releaseScope := {scope with history := "other-history"})) == some .contextMismatch
#guard refusal (replay validDates (publishedAt := 19)) == some .clockMismatch
#guard refusal (replay validDates (reviewedAt := 19)) == some .custodyRejected
#guard refusal (replay #[tuned, reserve, blind (pin "31") 10, fit]) == some .custodyRejected
#guard (match replay #[tuned, reserve, blind (pin "31") 20, fit] (reviewedAt := 20) with
  | some (.ok _) => true
  | _ => false)
#guard refusal (replay #[tuned, reserve, blind (pin "31") 15, date "fit" "21" "fitting" (reading (pin "30") 21)]) ==
  some .custodyRejected
#guard refusal (replay #[tuned, blind (pin "31") 15, fit]) == some .rosterMismatch
#guard refusal (replay #[tuned, reserve, date "blind" "22" "independent" (reading (pin "31") 15), fit]) ==
  some .rosterMismatch
#guard refusal (replay #[date "tuned" "22" "independent" (reading (pin "30") 15), reserve, blind (pin "31") 15, fit]) ==
  some .rosterMismatch
#guard refusal (replay #[tuned, reserve, blind (pin "30") 15, fit]) == some .previousExposure
#guard refusal (replay #[tuned, reserve, blind (pin "26") 15, fit]) == some .previousExposure
#guard refusal (replay #[tuned, reserve, blind (pin "15") 15, fit]) == some .previousExposure
#guard refusal (replay #[tuned, reserve, blind scope.archive 15, fit]) == some .previousExposure
#guard refusal (replay validDates (publicEvidence := [pin "31"])) == some .previousExposure
#guard refusal (replay #[tuned, blind (pin "31") 15,
  date "reserve" "24" "independent" (reading {(pin "31") with bytes := 2} 16), fit]) == some .independentAlias

#print axioms CheckedRelease.registered_role
#print axioms CheckedRelease.independent_after_adoption
#print axioms CheckedRelease.independent_separation

end GeoLean.DatedControlReleaseFixture
