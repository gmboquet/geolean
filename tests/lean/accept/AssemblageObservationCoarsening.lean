import GeoLean.Validation.AssemblageSelectedOriginalStudyReport
import Lean.Data.Json

namespace GeoLean.AssemblageObservationCoarseningFixture

open GeoLean.General.AssemblageLikelihoodSource
open GeoLean.Validation.AssemblageObservation
open GeoLean.Validation.SharedBiasOriginals (Document)
open GeoLean.General (SourceIndex)
open Lean (Json toJson)

private def paths : List TaphonomicPath := [
  ⟨1, 1, [.positive, .negative], 1 / 2, 1 / 4⟩,
  ⟨1, 1, [.negative, .negative], 1 / 4, 1 / 2⟩,
  ⟨1, 0, [.unreported, .negative], 1 / 4, 1 / 4⟩,
]

private def response : Assemblage := ⟨1, paths⟩

#guard decide (assemblageLikelihood response [.positive, .negative] (1 / 2) = 3 / 8)
#guard decide (assemblageLikelihood response [.negative, .negative] (1 / 2) = 3 / 8)
#guard decide (assemblageLikelihood response [.unreported, .negative] (1 / 2) = 1 / 4)
#guard decide (assemblageLikelihood response [.unknown, .negative] (1 / 2) = 1)
#guard decide (assemblageLikelihood response [.unknown, .unknown] (1 / 2) = 1)
#guard decide (assemblageLikelihood response [.unknown, .unreported] (1 / 2) = 0)
#guard decide (assemblageLikelihood response [.unknown] (1 / 2) = 0)
#guard decide (compatiblePaths paths [.unknown, .negative] = paths)
#guard !callsMatch [.unreported, .negative] [.negative, .negative]

private def assayOriginal : String := r#"{
  "format": "scicert-joint-fossil-assemblage-assay/1",
  "taxa": ["tax-a", "tax-b"],
  "regime": "original-deposit",
  "reference_stage": "before-transport-and-preservation",
  "opportunity": "sha256:0000000000000000000000000000000000000000000000000000000000000001",
  "methods": {
    "reference": "sha256:0000000000000000000000000000000000000000000000000000000000000002",
    "taphonomy": "sha256:0000000000000000000000000000000000000000000000000000000000000003",
    "classification": "sha256:0000000000000000000000000000000000000000000000000000000000000004"
  },
  "endmembers": ["low", "high"],
  "assemblages": [
    {"true_taxa": [], "paths": [
      {"preserved": [], "recovered": [],
        "calls": {"tax-a": "negative", "tax-b": "negative"}, "weights": ["1/1", "1/1"]}
    ]},
    {"true_taxa": ["tax-a", "tax-b"], "paths": [
      {"preserved": ["tax-a"], "recovered": ["tax-a"],
        "calls": {"tax-a": "positive", "tax-b": "negative"}, "weights": ["1/2", "1/4"]},
      {"preserved": ["tax-a"], "recovered": ["tax-a"],
        "calls": {"tax-a": "negative", "tax-b": "negative"}, "weights": ["1/4", "1/2"]},
      {"preserved": ["tax-a"], "recovered": [],
        "calls": {"tax-a": "unreported", "tax-b": "negative"}, "weights": ["1/4", "1/4"]}
    ]}
  ]
}"#

private def originalResponse (text : String) : Option Assay :=
  decodeBytes decodeAssay text.toUTF8.data.toList {bytes := 65536}

private def selectedResponse (text : String) : Option Assemblage := do
  let decoded ← originalResponse text
  decoded.assemblages.find? (fun response => response.truth == 3)

private def originalLikelihood (observed : List Call) (fraction : ℚ) : Option ℚ :=
  (selectedResponse assayOriginal).map (fun response => assemblageLikelihood response observed fraction)

#guard originalLikelihood [.unknown, .unknown] 0 == some 1
#guard originalLikelihood [.unknown, .unknown] (3 / 4) == some 1
#guard originalLikelihood [.unknown, .unknown] 1 == some 1
#guard originalLikelihood [.positive, .negative] (3 / 4) == some (5 / 16)
#guard originalLikelihood [.unreported, .negative] (3 / 4) == some (1 / 4)
#guard (originalResponse (assayOriginal.replace "\"1/2\", \"1/4\"" "\"3/4\", \"1/4\"")).isNone
#guard (originalResponse (assayOriginal.replace "\"recovered\": [\"tax-a\"]" "\"recovered\": [\"tax-b\"]")).isNone
#guard (originalResponse (assayOriginal.replace "\"1/2\", \"1/4\"" "\"-1/2\", \"1/4\"")).isNone

#guard (originalResponse (assayOriginal.replace
  r#""calls": {"tax-a": "negative", "tax-b": "negative"}, "weights": ["1/4", "1/2"]"#
  r#""calls": {"tax-a": "positive", "tax-b": "negative"}, "weights": ["1/4", "1/2"]"#)).isNone
#guard (originalResponse ((assayOriginal.replace r#""1/2", "1/4""# r#""0/1", "0/1""#).replace
  r#""1/4", "1/2""# r#""3/4", "3/4""#)).isNone
#guard (originalResponse ((assayOriginal.replace r#""1/2", "1/4""# r#""0/1", "1/4""#).replace
  r#""1/4", "1/2""# r#""3/4", "1/2""#)).isSome

private def originalEventWeights (truth : ℕ) : Option (List (ℚ × ℚ)) := do
  let assay ← originalResponse assayOriginal
  let row ← assay.assemblages.find? (fun item => item.truth == truth)
  return (calibrationEvents assay.taxa row).map eventEndmembers

#guard (originalEventWeights 0).isSome
#guard (originalEventWeights 0).getD [(1, 1)] == []
#guard ((originalEventWeights 3).getD []).isPerm
  [(1 / 2, 1 / 4), (1 / 4, 1 / 2), (1 / 4, 1 / 4), (3 / 4, 3 / 4)]

private def crossTaxonResponse : Assemblage := ⟨3, [
  ⟨3, 3, [.positive, .positive], 1 / 4, 1 / 4⟩,
  ⟨3, 3, [.positive, .negative], 1 / 4, 1 / 4⟩,
  ⟨3, 3, [.negative, .positive], 1 / 4, 1 / 4⟩,
  ⟨3, 3, [.unreported, .negative], 1 / 4, 1 / 4⟩,
]⟩

private def crossEvents := calibrationEvents ["tax-a", "tax-b"] crossTaxonResponse

#guard decide (((.taxonCall 0 .positive : CalibrationSelector).paths crossTaxonResponse) ∈ crossEvents)
#guard decide (((.taxonCall 1 .positive : CalibrationSelector).paths crossTaxonResponse) ∈ crossEvents)
#guard crossEvents.length == 7

private def packetOriginal (firstCall secondCall : String) (assayText : String := assayOriginal)
    (historyPriors : String × String := ("1/2", "1/2")) : String :=
  (r#"{"format": "scicert-joint-assemblage-likelihood/0.1", "assay": "# ++ assayText ++ r#",
    "history_source": "sha256:0000000000000000000000000000000000000000000000000000000000000005",
    "observation": {
      "source": "sha256:0000000000000000000000000000000000000000000000000000000000000006",
      "genealogy": "sha256:0000000000000000000000000000000000000000000000000000000000000007",
      "sample": "held-specimen", "family": "held-deposit", "event": "sampled-contact",
      "calls": {"tax-a": "observed-a", "tax-b": "observed-b"}
    },
    "histories": [
      {"id": "target", "prior": "target-prior", "distribution": [
        {"true_taxa": ["tax-a", "tax-b"], "probability": "3/4"},
        {"true_taxa": [], "probability": "1/4"}
      ]},
      {"id": "alternative", "prior": "alternative-prior", "distribution": [
        {"true_taxa": ["tax-a", "tax-b"], "probability": "1/4"},
        {"true_taxa": [], "probability": "3/4"}
      ]}
    ],
    "shared_fraction": "3/4",
    "calibration": {
      "plan": "sha256:0000000000000000000000000000000000000000000000000000000000000008",
      "register": "sha256:0000000000000000000000000000000000000000000000000000000000000009",
      "mixture_interval": ["1/2", "7/8"],
      "reference_families": ["training-deposit"]
    }
  }"#).replace "observed-a" firstCall |>.replace "observed-b" secondCall
      |>.replace "target-prior" historyPriors.1 |>.replace "alternative-prior" historyPriors.2

private def replayOriginal (packet : String) : Option ReplayResult :=
  decodeBytes decodeReplay packet.toUTF8.data.toList {bytes := 65536}

private def projected (firstCall : String) : Option (ℚ × List (String × ℚ × ℚ)) :=
  (replayOriginal (packetOriginal firstCall "negative")).map fun result =>
    (result.conditioningMass, result.histories.map fun history => (history.id, history.likelihood, history.posterior))

#guard projected "positive" == some (5 / 32, [("target", 15 / 64, 3 / 4), ("alternative", 5 / 64, 1 / 4)])
#guard projected "unknown" == some (1, [("target", 1, 1 / 2), ("alternative", 1, 1 / 2)])
#guard projected "unreported" == some (1 / 8, [("target", 3 / 16, 3 / 4), ("alternative", 1 / 16, 1 / 4)])
#guard projected "negative" == some (23 / 32, [("target", 37 / 64, 37 / 92), ("alternative", 55 / 64, 55 / 92)])
#guard (replayOriginal (packetOriginal "unknown" "positive")).isNone
#guard (replayOriginal ((packetOriginal "positive" "negative").replace "\"prior\": \"1/2\"" "\"prior\": \"1/3\"")).isNone
#guard (replayOriginal ((packetOriginal "positive" "negative").replace
  "\"probability\": \"3/4\"" "\"probability\": \"1/2\"")).isNone
#guard (replayOriginal ((packetOriginal "positive" "negative").replace
  "\"shared_fraction\": \"3/4\"" "\"shared_fraction\": \"1/1\"")).isNone

-- Synthetic measured pins with real byte counts exercise the kernel bindings.
private def measured (tag text : String) : Document :=
  let bytes := text.toUTF8.data.toList
  ⟨bytes, ⟨"sha256:000000000000000000000000000000000000000000000000000000000000000" ++ tag, bytes.length⟩⟩

private def replayDocument := measured "a" (packetOriginal "positive" "negative")

private def sourceDocuments : List Document :=
  [measured "1" "reference opportunity", measured "2" "reference label", measured "3" "taphonomy method",
   measured "4" "classifier method", measured "5" "original ordered histories", measured "6" "observed calls",
   measured "7" "specimen genealogy", measured "8" "adopted calibration plan", measured "9" "calibration register"]

private def selectOriginal (packet : Document) (roles : List Document) : OriginalSelection :=
  ⟨packet.measured, roles.map Document.measured⟩

private def approved := selectOriginal replayDocument sourceDocuments

private def checkPinned (selection : OriginalSelection) (packet : Document) (roles : List Document) :
    Except OriginalReplayFailure ReplayResult :=
  (checkOriginalReplay selection packet roles {bytes := 65536}).map CheckedOriginalReplay.result

private def refusal : Except OriginalReplayFailure ReplayResult → Option OriginalReplayFailure
  | .error reason => some reason
  | .ok _ => none

#guard decide ((checkPinned approved replayDocument sourceDocuments).toOption =
  replayOriginal (packetOriginal "positive" "negative"))
#guard refusal (checkPinned approved replayDocument sourceDocuments.reverse) == some .evidenceMismatch
#guard refusal (checkPinned (selectOriginal replayDocument sourceDocuments.reverse) replayDocument sourceDocuments.reverse) ==
  some .roleMismatch
#guard refusal (checkPinned approved replayDocument (sourceDocuments.drop 1)) == some .evidenceMismatch
#guard refusal (checkPinned approved replayDocument (sourceDocuments.modify 0 (fun doc => {doc with contents := []}))) ==
  some .evidenceMismatch
#guard refusal (checkPinned approved {replayDocument with contents := []} sourceDocuments) == some .packetMismatch
#guard refusal (checkPinned (selectOriginal replayDocument [replayDocument]) replayDocument [replayDocument]) ==
  some .packetAlias
#guard (let incompatible := measured "b" (packetOriginal "unknown" "positive")
  refusal (checkPinned (selectOriginal incompatible sourceDocuments) incompatible sourceDocuments)) == some .packetRejected

private def acquisitionOriginal (firstCall : String) : String := r#"{
  "format": "scicert-historical-fossil-assemblage-acquisition/1",
  "assay": "sha256:000000000000000000000000000000000000000000000000000000000000000c",
  "method": "sha256:0000000000000000000000000000000000000000000000000000000000000004",
  "opportunity": "sha256:0000000000000000000000000000000000000000000000000000000000000001",
  "association": "in-situ-at-deposition",
  "sample": "held-specimen", "family": "held-deposit", "event": "sampled-contact",
  "effort": 1,
  "calls": {"tax-a": "observed-a", "tax-b": "negative"},
  "genealogy": "sha256:0000000000000000000000000000000000000000000000000000000000000007"
}"#.replace "observed-a" firstCall

private inductive AcquisitionResult
  | acquired (calls : List Call) (effort : ℕ) (conditioning : ℚ)
  | rejected (reason : AcquisitionFailure)
  deriving DecidableEq

private structure ReferenceFixtureInput where
  families : List String
  plan : Document
  register : Document

private def packetFixture (call originalReading packetAssay : String)
    (reference : Option ReferenceFixtureInput) (calibrationClaim : Option (String × String))
    (historyPriors : String × String) : Document × List Document :=
  let packetText := packetOriginal call "negative" packetAssay historyPriors
  let packetText := match calibrationClaim with
    | none => packetText
    | some (lower, upper) => packetText.replace "[\"1/2\", \"7/8\"]" (toJson [lower, upper]).compress
  let packet := measured "a" (match reference with
    | none => packetText
    | some input => packetText.replace "[\"training-deposit\"]" (toJson input.families).compress)
  let evidence := sourceDocuments.modify 5 (fun _ => measured "6" originalReading)
  let evidence := match reference with
    | none => evidence
    | some input => (evidence.modify 7 (fun _ => input.plan)).modify 8 (fun _ => input.register)
  (packet, evidence)

private def withAcquisition {α : Type} (call originalReading originalAssay : String)
    (project : ∀ {selection packet evidence limits}
      (replay : CheckedOriginalReplay selection packet evidence limits) {assayPin assayOriginal},
      CheckedAcquisition replay assayPin assayOriginal → α) (reference : Option ReferenceFixtureInput := none)
    (calibrationClaim : Option (String × String) := none) (packetAssay : String := assayOriginal)
    (historyPriors : String × String := ("1/2", "1/2")) :
    Option (Except AcquisitionFailure α) := do
  let (packet, evidence) := packetFixture call originalReading packetAssay reference calibrationClaim historyPriors
  let assay := measured "c" originalAssay
  let replay ← (checkOriginalReplay (selectOriginal packet evidence) packet evidence {bytes := 65536}).toOption
  return (checkAcquisition replay assay.measured assay).map (project replay)

private def acquisitionReplay (call originalReading : String) (originalAssay : String := assayOriginal) :
    Option AcquisitionResult := do
  let result ← withAcquisition call originalReading originalAssay
    fun {_ _ _ _} replay {_ _} acquisition =>
      AcquisitionResult.acquired acquisition.reading.val.calls acquisition.reading.val.effort replay.result.conditioningMass
  match result with
  | .error reason => return .rejected reason
  | .ok acquired => return acquired

#guard decide (acquisitionReplay "unknown" (acquisitionOriginal "unknown") =
  some (.acquired [.unknown, .negative] 1 1))
#guard decide (acquisitionReplay "unreported" (acquisitionOriginal "unreported") =
  some (.acquired [.unreported, .negative] 1 (1 / 8)))
#guard decide (acquisitionReplay "unknown" (acquisitionOriginal "negative") = some (.rejected .supportMismatch))
#guard decide (acquisitionReplay "unknown" ((acquisitionOriginal "unknown").replace "\"effort\": 1" "\"effort\": 2") =
  some (.rejected .supportMismatch))
#guard decide (acquisitionReplay "unknown" ((acquisitionOriginal "unknown").replace "in-situ-at-deposition" "reworked") =
  some (.rejected .supportMismatch))
#guard decide (acquisitionReplay "unknown" ((acquisitionOriginal "unknown").replace "held-specimen" "foreign-specimen") =
  some (.rejected .supportMismatch))
#guard decide (acquisitionReplay "unknown" ((acquisitionOriginal "unknown").replace "sha256:0000000000000000000000000000000000000000000000000000000000000004" "sha256:0000000000000000000000000000000000000000000000000000000000000002") =
  some (.rejected .supportMismatch))
#guard decide (acquisitionReplay "unknown" (acquisitionOriginal "unknown") (assayOriginal.replace "original-deposit" "new-deposit") =
  some (.rejected .embeddedAssayMismatch))
#guard decide (acquisitionReplay "unknown" "[]" = some (.rejected .acquisitionRejected))

private def registerOriginal (role : String) : String := r#"{
  "format": "scicert-fossil-assemblage-opportunities/1",
  "chronology": "sha256:000000000000000000000000000000000000000000000000000000000000000e",
  "assay": "sha256:000000000000000000000000000000000000000000000000000000000000000c",
  "records": [
    {"source": "sha256:000000000000000000000000000000000000000000000000000000000000000d", "sample": "fit-specimen", "family": "fit-deposit",
     "event": "fit-contact", "role": "fit"},
    {"source": "sha256:0000000000000000000000000000000000000000000000000000000000000006", "sample": "held-specimen", "family": "held-deposit",
     "event": "sampled-contact", "role": "chosen-role"}
  ]
}"#.replace "chosen-role" role

private inductive RegistrationResult
  | registered (role : ObservationRole)
  | rejected (reason : ObservationRegisterFailure)
  deriving DecidableEq

private def fixtureRegister (text : String) (assayPin : SourceIndex) (limits : GeoLean.Wire.Limits) :=
  let original := measured "f" text
  let chronology := (measured "e" "selected chronology").measured
  checkObservationRegister ⟨original.measured, chronology, assayPin⟩ original limits

private def registeredReplay (originalRegister : String) : Option RegistrationResult := do
  let result ← withAcquisition "positive" (acquisitionOriginal "positive") assayOriginal
    fun {_ _ _ limits} _ {assayPin _} acquisition => do
      let register ← fixtureRegister originalRegister assayPin limits
      let joined ← registerAcquisition register acquisition
      return joined.record.role
  let registration ← result.toOption
  match registration with
  | .ok role => return .registered role
  | .error reason => return .rejected reason

#guard decide (registeredReplay (registerOriginal "withheld") = some (.registered .withheld))
#guard decide (registeredReplay (registerOriginal "fit") = some (.registered .fit))
#guard decide (registeredReplay (registerOriginal "tuned") = some (.registered .tuned))
#guard decide (registeredReplay ((registerOriginal "withheld").replace "fit-specimen" "held-specimen") =
  some (.rejected .invalidRoster))
#guard decide (registeredReplay ((registerOriginal "withheld").replace "fit-deposit" "held-deposit") =
  some (.rejected .invalidRoster))
#guard decide (registeredReplay ((registerOriginal "withheld").replace "sha256:000000000000000000000000000000000000000000000000000000000000000d" "sha256:0000000000000000000000000000000000000000000000000000000000000006") =
  some (.rejected .invalidRoster))
#guard decide (registeredReplay ((registerOriginal "withheld").replace "\"fit\"" "\"tuned\"") =
  some (.rejected .invalidRoster))
#guard decide (registeredReplay ((registerOriginal "withheld").replace "held-specimen" "foreign-specimen") =
  some (.rejected .unregisteredAcquisition))
#guard decide (registeredReplay ((registerOriginal "withheld").replace "sampled-contact" "foreign-contact") =
  some (.rejected .registeredIdentityMismatch))
#guard decide (registeredReplay ((registerOriginal "withheld").replace "sha256:000000000000000000000000000000000000000000000000000000000000000e" "sha256:000000000000000000000000000000000000000000000000000000000000000b") =
  some (.rejected .registerScopeMismatch))

private inductive LineageControl
  | exact
  | missing
  | reordered
  | reusedGenealogy
  | foreignGenealogy
  | changedActiveReading
  | exposedSource
  | exposedFamily

private inductive ReadingSnapshot
  | truth (mask : Option ℕ)
  | physical (preserved recovered : Option ℕ)
  | calls (outcomes : List Call)
  deriving DecidableEq

private def snapshotReading {stage : ReferenceStage} : ReferenceReading stage → ReadingSnapshot
  | .truth mask => .truth mask
  | .physical preserved recovered => .physical preserved recovered
  | .classified calls => .calls calls

private inductive LineageResult
  | admitted (roles : List ObservationRole) (withheldFamilies : List String)
  | rejected (reason : LineageFailure)
  | ancestryAdmitted (n : ℕ)
  | ancestryRejected (reason : AncestryFailure)
  | referenceAdmitted (risk : ℚ) (bits : ℕ) (trials : List ReferenceKind)
  | referenceRejected (reason : ReferenceRegistrationFailure)
  | streamAdmitted (trials : List (String × ReadingSnapshot)) (upstream : List String)
  | streamRejected (reason : ReferenceStreamFailure)
  | bundleAdmitted (sources genealogies : ℕ)
  | bundleRejected (reason : ReferenceOriginalsFailure)
  | trialsJoined (rows : List (String × Option ℕ × Option ℕ × Option ℕ × List Call))
  | trialsRejected (reason : ReferenceTrialFailure)
  | trialSupport (rows : List (String × Option ℕ × List (ℕ × ℕ))) (adverse : List String)
  | eventCounts (unreported detected : CalibrationCounts) (statuses : List EventTrialStatus) (adverse : List String)
  | eventReplay (counts : CalibrationCounts) (risk : ℚ)
      (endmembers interval support : ℚ × ℚ) (adverse : List String)
  | eventBatch (risk : ℚ) (events : List (List Call × CalibrationCounts × (ℚ × ℚ))) (adverse : List String)
  | mixtureSupport (support : ℚ × ℚ) (adverse : List String)
  | calibrationSupported (support : ℚ × ℚ)
  | calibrationEmpty (support : ℚ × ℚ)
  | calibrationIncompatible (adverse : List String)
  | calibrated (support : ℚ × ℚ) (conditioning : ℚ)
  | likelihoodEndpoints (lower upper : LikelihoodPoint)
  | conditioning (scope : ConditioningScope)
  | posteriorBand (target alternative : ℚ × ℚ) (registered : List ℚ)
  | preference (status : PreferenceStatus) (conditioning : ConditioningScope)
  | calibrationRejected (reason : CalibratedOriginalFailure)
  deriving DecidableEq

private inductive ReferenceAnalysis
  | paths
  | counts
  | event
  | batch
  | support
  | assessment
  | calibrated
  | likelihood
  | conditioning
  | posteriorBand
  | preference

private inductive AncestryControl
  | exact
  | specimen
  | crop
  | site
  | exposed
  | missing
  | reordered
  | foreignRegister
  | staleWarrant
  deriving DecidableEq

private def pinValue (source : SourceIndex) : Json :=
  Json.mkObj [("sha256", .str source.digest), ("bytes", toJson source.bytes)]

private def ancestryRoot (tag : String) : SourceIndex :=
  ⟨"sha256:fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff" ++ tag, 1⟩

private def ancestryEntry (originals : AcquisitionOriginals) (sample family : String)
    (specimen imageParent site : SourceIndex) : Json :=
  Json.mkObj [("acquisition", pinValue originals.acquisition.measured), ("genealogy", pinValue originals.genealogy.measured),
    ("sample", .str sample), ("family", .str family), ("specimen", pinValue specimen),
    ("image_parent", pinValue imageParent), ("site", pinValue site)]

private def ancestryOriginal (fitting held : AcquisitionOriginals) (check : AncestryControl) : Document :=
  let prior := ancestryEntry fitting "fit-specimen" "fit-deposit"
    (ancestryRoot "1") (ancestryRoot "2") (ancestryRoot "3")
  let withheld := ancestryEntry held "held-specimen" "held-deposit"
    (ancestryRoot (if check = .specimen then "1" else "4"))
    (ancestryRoot (if check = .crop then "2" else "5"))
    (ancestryRoot (if check = .site then "3" else "6"))
  let entries := if check = .missing then #[prior] else if check = .reordered then #[withheld, prior] else #[prior, withheld]
  let register := if check = .foreignRegister then ancestryRoot "a" else (measured "f" (registerOriginal "withheld")).measured
  let exposed := if check = .exposed then #[pinValue (ancestryRoot "5")] else #[]
  measured "0" (Json.mkObj [("format", .str "geolean-assemblage-specimen-ancestry/1"),
    ("register", pinValue register), ("entries", .arr entries), ("exposed_roots", .arr exposed)]).compress

private inductive ReferenceControl
  | exact
  | wrongAssay
  | foreignRegime
  | foreignPlan
  | wrongPrecision
  | missingFamily
  | duplicateTrial
  | reusedGenealogy
  | exposedGenealogy
  | exposedFamily
  | unresolvedTrial
  | replicated
  deriving DecidableEq

private def referenceReplicates : List (String × String × SourceIndex) :=
  (List.range 3).map fun i =>
    let label := toString i
    ("replicate-" ++ label, "replicated-deposit-" ++ label,
      ⟨"sha256:ddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd" ++ label, 1⟩)

private def referenceInput (check : ReferenceControl) : ReferenceFixtureInput :=
  let referenceFamily := if check = .exposedFamily then "fit-deposit" else "training-deposit"
  let family := if check = .missingFamily then "omitted-deposit" else referenceFamily
  let referenceGenealogy := if check = .exposedGenealogy then (measured "7" "held specimen genealogy").measured
    else ancestryRoot "7"
  let blankGenealogy := if check = .reusedGenealogy then referenceGenealogy else ancestryRoot "8"
  let trial (name family kind : String) (genealogy : SourceIndex) :=
    Json.mkObj [("trial", .str name), ("family", .str family), ("kind", .str kind), ("genealogy", .str genealogy.digest)]
  let trials := #[
    trial "blank" "blank-deposit" "process-blank" blankGenealogy,
    trial (if check = .duplicateTrial then "blank" else "reference") family "reference" referenceGenealogy]
  let trials := if check = .unresolvedTrial then
      trials.push (trial "uncertain" "uncertain-deposit" "reference" (ancestryRoot "f"))
    else trials
  let trials := if check = .replicated then
      trials ++ (referenceReplicates.map fun row => trial row.1 row.2.1 "reference" row.2.2).toArray
    else trials
  let plan := Json.mkObj [("format", .str "scicert-joint-fossil-reference-plan/1"),
    ("assay", .str (if check = .wrongAssay then "sha256:000000000000000000000000000000000000000000000000000000000000000a" else "sha256:000000000000000000000000000000000000000000000000000000000000000c")),
    ("regime", .str (if check = .foreignRegime then "foreign-deposit" else "original-deposit")),
    ("risk", .str "1/20"), ("dyadic_bits", toJson (if check = .wrongPrecision then (33 : ℕ) else 16)),
    ("refinement_depth", toJson (6 : ℕ)), ("trials", .arr trials)]
  let register := Json.mkObj [("format", .str "scicert-joint-fossil-reference-register/1"),
    ("calibration_plan", .str (if check = .foreignPlan then "sha256:000000000000000000000000000000000000000000000000000000000000000b" else "sha256:0000000000000000000000000000000000000000000000000000000000000008")),
    ("streams", Json.mkObj [("reference", .str (ancestryRoot "9").digest),
      ("taphonomy", .str (ancestryRoot "a").digest), ("classification", .str (ancestryRoot "b").digest)])]
  let families := [referenceFamily, "blank-deposit"] ++ (if check = .unresolvedTrial then ["uncertain-deposit"] else [])
  let families := if check = .replicated then families ++ referenceReplicates.map (·.2.1) else families
  ⟨families, measured "8" plan.compress, measured "9" register.compress⟩

private inductive StreamControl
  | exact
  | nullTruth
  | staleOriginal
  | foreignStream
  | wrongRole
  | wrongMethod
  | missingTrial
  | duplicateTrial
  | foreignFamily
  | zeroEffort
  | reusedUpstream
  | nullBlank
  | positiveBlank
  | foreignTruth
  | inconsistentRecovery
  | coarsenedCalls
  | impossibleCall
  | positiveCall
  deriving DecidableEq

private def fixtureParent (stage : ReferenceStage) : SourceIndex :=
  ancestryRoot (match stage with | .reference => "c" | .taphonomy => "d" | .classification => "e")

private def streamFixture (stage : ReferenceStage) (control : StreamControl) (parent : Option SourceIndex := none)
    (device : Option String := none) (ordered : Bool := false) (extra : Bool := false)
    (replicated : Bool := false) : Document :=
  let tag := match stage with | .reference => "9" | .taphonomy => "a" | .classification => "b"
  let method := match stage with | .reference => "sha256:0000000000000000000000000000000000000000000000000000000000000002" | .taphonomy => "sha256:0000000000000000000000000000000000000000000000000000000000000003" | .classification => "sha256:0000000000000000000000000000000000000000000000000000000000000004"
  let fields (blank : Bool) : List (String × Json) := match stage with
    | .reference =>
      let positive := Json.arr #[.str "tax-a", .str "tax-b"]
      let mask := if blank then
          if control = .nullBlank then .null else if control = .positiveBlank then positive else .arr #[]
        else if control = .nullTruth then .null else if control = .foreignTruth then .arr #[.str "tax-a"] else positive
      [("true_taxa", mask)]
    | .taphonomy =>
      [("preserved", if blank then .arr #[] else .arr #[.str "tax-a"]),
       ("recovered", if blank then .arr #[] else if control = .inconsistentRecovery then .arr #[.str "tax-b"] else .null)]
    | .classification => [("calls", Json.mkObj
      [("tax-a", .str (if blank || decide (control = .coarsenedCalls) then "unknown"
        else if control = .positiveCall then "positive" else "unreported")),
       ("tax-b", .str (if !blank && decide (control = .impossibleCall) then "positive" else "negative"))])]
  let row (trial family : String) (blank : Bool) :=
    Json.mkObj ([("trial", .str trial), ("family", .str family),
      ("opportunities", toJson (if control = .zeroEffort then (0 : ℕ) else 1))] ++ fields blank)
  let blank := row "blank" "blank-deposit" true
  let reference := row "reference" (if control = .foreignFamily then "foreign-family" else "training-deposit") false
  let trials := if control = .missingTrial then #[blank] else
    if control = .duplicateTrial then #[blank, blank] else if ordered then #[blank, reference] else #[reference, blank]
  let missing : List (String × Json) := match stage with
    | .reference => [("true_taxa", .null)]
    | .taphonomy => [("preserved", .null), ("recovered", .null)]
    | .classification => [("calls", Json.mkObj [("tax-a", .str "unknown"), ("tax-b", .str "unknown")])]
  let trials := if extra then trials.push (Json.mkObj ([("trial", .str "uncertain"),
    ("family", .str "uncertain-deposit"), ("opportunities", toJson (1 : ℕ))] ++ missing)) else trials
  let trials := if replicated then
      trials ++ (referenceReplicates.map fun original => row original.1 original.2.1 false).toArray
    else trials
  let upstream := if control = .reusedUpstream then (ancestryRoot tag).digest else (parent.getD (fixtureParent stage)).digest
  let text := (Json.mkObj [("format", .str "scicert-joint-fossil-assay-acquisition/1"),
    ("role", .str (if control = .wrongRole then "foreign" else stage.key)), ("assay", .str "sha256:000000000000000000000000000000000000000000000000000000000000000c"),
    ("acquisition", .str (device.getD (stage.key ++ "-device"))),
    ("method", .str (if control = .wrongMethod then "sha256:0000000000000000000000000000000000000000000000000000000000000001" else method)),
    ("trials", .arr trials), ("upstream", .arr #[.str upstream])]).compress
  let bytes := text.toUTF8.data.toList
  let pin := ancestryRoot (if control = .foreignStream then "d" else tag)
  ⟨bytes, {pin with bytes := bytes.length}⟩

private inductive BundleControl
  | exact
  | missingParent
  | staleParent
  | swappedGenealogy
  | sharedParent
  | exposedParent
  | repeatedDevice
  | unknownBlank
  | falseBlank
  | missingReference
  | outsideTruth
  | inconsistentPhysical
  | unresolvedTruth
  | coarsenedCalls
  | impossiblePath
  | replicatedPositive
  | replicatedUnreported
  deriving DecidableEq

private def opaqueFixture (pin : SourceIndex) (text : String) : Document :=
  let bytes := text.toUTF8.data.toList
  ⟨bytes, {pin with bytes := bytes.length}⟩

private def referenceBundle (check : BundleControl) : ReferenceOriginals :=
  let referenceParent := fixtureParent .reference
  let taphonomyParent := if check = .sharedParent then referenceParent else
    if check = .exposedParent then (measured "7" "held specimen genealogy").measured else fixtureParent .taphonomy
  let classificationParent := fixtureParent .classification
  let taphonomyDevice := if check = .repeatedDevice then some "reference-device" else none
  let referenceControl := match check with
    | .unknownBlank => StreamControl.nullBlank
    | .falseBlank => .positiveBlank
    | .missingReference => .nullTruth
    | .outsideTruth => .foreignTruth
    | _ => .exact
  let physicalControl := if check = .inconsistentPhysical then StreamControl.inconsistentRecovery else .exact
  let classificationControl := match check with
    | .coarsenedCalls => StreamControl.coarsenedCalls
    | .impossiblePath => .impossibleCall
    | .replicatedPositive => .positiveCall
    | _ => .exact
  let extra := decide (check = .unresolvedTruth)
  let replicated := decide (check = .replicatedPositive ∨ check = .replicatedUnreported)
  let referenceOriginal := opaqueFixture referenceParent "reference source"
  let referenceUpstream := if check = .missingParent then [] else
    if check = .staleParent then [{referenceOriginal with contents := []}] else [referenceOriginal]
  let genealogies := [opaqueFixture (ancestryRoot "8") "blank genealogy", opaqueFixture (ancestryRoot "7") "sample genealogy"]
  let genealogies := if extra then genealogies ++ [opaqueFixture (ancestryRoot "f") "uncertain genealogy"] else genealogies
  let genealogies := if replicated then
      genealogies ++ referenceReplicates.map (fun item => opaqueFixture item.2.2 (item.1 ++ " genealogy"))
    else genealogies
  ⟨⟨streamFixture .reference referenceControl (extra := extra) (replicated := replicated), referenceUpstream⟩,
    ⟨streamFixture .taphonomy physicalControl (some taphonomyParent) taphonomyDevice (ordered := true) (extra := extra)
      (replicated := replicated),
      [opaqueFixture taphonomyParent "taphonomy source"]⟩,
    ⟨streamFixture .classification classificationControl (extra := extra) (replicated := replicated),
      [opaqueFixture classificationParent "classifier source"]⟩,
    if check = .swappedGenealogy then genealogies.reverse else genealogies⟩

private def fittingOriginal (genealogy : Document := measured "b" "fitting specimen genealogy") :
    AcquisitionOriginals :=
  let fittingText := (((acquisitionOriginal "negative").replace "held-specimen" "fit-specimen").replace
    "held-deposit" "fit-deposit").replace "sampled-contact" "fit-contact"
  ⟨measured "d" (fittingText.replace "sha256:0000000000000000000000000000000000000000000000000000000000000007"
    genealogy.measured.digest), genealogy⟩

private def lineageReplay (check : LineageControl) (ancestry : Option AncestryControl := none)
    (reference : Option ReferenceControl := none) (stream : Option (ReferenceStage × StreamControl) := none)
    (bundle : Option BundleControl := none) (join : Bool := false) (analysis : Option ReferenceAnalysis := none)
    (calibrationClaim : Option (String × String) := none) (observationCall : String := "positive")
    (assayText : String := assayOriginal) (historyPriors : String × String := ("1/2", "1/2")) :
    Option LineageResult := do
  let heldText := acquisitionOriginal observationCall
  let held : AcquisitionOriginals := ⟨measured "6" heldText, measured "7" "held specimen genealogy"⟩
  let fittingGenealogy := match check with
    | .reusedGenealogy => held.genealogy
    | _ => measured "b" "fitting specimen genealogy"
  let fitting := fittingOriginal fittingGenealogy
  let originals := match check with
    | .missing => [fitting]
    | .reordered => [held, fitting]
    | .foreignGenealogy => [fitting, {held with genealogy := fitting.genealogy}]
    | .changedActiveReading =>
      [fitting, {held with acquisition := measured "6" (acquisitionOriginal "unknown")}]
    | _ => [fitting, held]
  let exposure : ObservationExposure := match check with
    | .exposedSource => ⟨[held.genealogy.measured], []⟩
    | .exposedFamily => ⟨[], ["held-deposit"]⟩
    | _ => ⟨[], []⟩
  let result ← withAcquisition observationCall heldText assayText (reference := reference.map referenceInput)
    (calibrationClaim := calibrationClaim) (packetAssay := assayText) (historyPriors := historyPriors)
    fun {_ _ _ limits} replay {assayPin _} acquisition => do
      let register ← (fixtureRegister (registerOriginal "withheld") assayPin limits).toOption
      let selected ← (registerAcquisition register acquisition).toOption
      match checkObservationLineage selected originals exposure with
      | .error reason => return LineageResult.rejected reason
      | .ok checked =>
        match ancestry with
        | none => return .admitted (checked.checked.rows.map fun row => row.record.role) (withheldFamilies checked.checked.rows)
        | some scenario =>
          let source := ancestryOriginal fitting held scenario
          let original := if scenario = .staleWarrant then {source with contents := []} else source
          match checkSpecimenAncestry checked source.measured original with
          | .error reason => return .ancestryRejected reason
          | .ok warrant =>
            if reference.isSome then
              match checkReferenceRegistration warrant with
              | .error reason => return .referenceRejected reason
              | .ok result =>
                match stream with
                | none =>
                  match bundle with
                  | none =>
                    let kinds := result.plan.val.trials.map ReferenceTrial.kind
                    return .referenceAdmitted result.plan.val.risk result.plan.val.dyadicBits kinds
                  | some scenario =>
                    let originals := referenceBundle scenario
                    match checkReferenceOriginals result originals with
                    | .error reason => return .bundleRejected reason
                    | .ok closure =>
                      if join then
                        match checkReferenceTrials closure with
                        | .error reason => return .trialsRejected reason
                        | .ok joined =>
                          match analysis with
                          | some .paths =>
                            let snapshot := joined.rows.map fun row =>
                              (row.declared.trial, row.truth.row.reading.truthMask,
                                row.compatibleResponses.map fun response =>
                                  (response.truth, (row.compatiblePaths response).length))
                            return .trialSupport snapshot (joined.incompatible.map fun row => row.declared.trial)
                          | some .counts =>
                            let response ← replay.decoded.val.assay.assemblages.find? (fun row => row.truth == 3)
                            let unreported := (CalibrationSelector.taxonCall 0 .unreported).paths response
                            let detected := (CalibrationSelector.taxonCall 0 .positive).paths response
                            return .eventCounts (joined.eventCounts response unreported)
                              (joined.eventCounts response detected) (joined.eventStatuses response unreported)
                              (joined.incompatible.map fun row => row.declared.trial)
                          | some .event =>
                            let roster := calibrationEventRoster replay.decoded.val.assay
                            let selected ← roster.attach.find? fun event =>
                              event.val.response.truth == 3 &&
                                event.val.paths == (CalibrationSelector.taxonCall 0 .unreported).paths
                                  event.val.response
                            let risk := calibrationPerBoundRisk result.plan.val.risk roster.length
                            let valid := calibrationPerBoundRisk_valid roster.length result.valid.1.1 result.valid.1.2
                            let constraint := replayCalibrationEvent (bits := result.plan.val.dyadicBits)
                              (risk := risk) joined selected.val selected.property valid.1 valid.2
                            return .eventReplay constraint.counts risk constraint.endmembers constraint.probabilityBand
                              (constraint.restrict (0, 1)) (joined.incompatible.map fun row => row.declared.trial)
                          | some .batch | some .support | some .assessment =>
                            match replayOriginalCalibrationBatch closure with
                            | .error reason => return .trialsRejected reason
                            | .ok batch =>
                              match analysis with
                              | some .support =>
                                return .mixtureSupport batch.mixtureSupport batch.incompatibleIds
                              | some .assessment =>
                                match batch.assess with
                                | .supported _ _ => return .calibrationSupported batch.mixtureSupport
                                | .emptyBand _ _ => return .calibrationEmpty batch.mixtureSupport
                                | .incompatible _ => return .calibrationIncompatible batch.incompatibleIds
                              | _ =>
                                let events := batch.events.map fun constraint =>
                                  (constraint.event.paths.map (fun path => path.calls[0]?.getD .unknown),
                                    constraint.counts, constraint.probabilityBand)
                                return .eventBatch (calibrationPerBoundRisk result.plan.val.risk batch.events.length)
                                  events batch.incompatibleIds
                          | some .calibrated | some .likelihood | some .conditioning | some .posteriorBand
                          | some .preference =>
                            match checkCalibratedOriginal closure with
                            | .error reason => return .calibrationRejected reason
                            | .ok calibrated =>
                              match analysis with
                              | some .likelihood =>
                                let points := calibrated.likelihoodEndpoints
                                return .likelihoodEndpoints points.1 points.2
                              | some .conditioning =>
                                let points := calibrated.likelihoodEndpoints
                                return .conditioning (conditioningScope points.1 points.2)
                              | some .posteriorBand =>
                                let band := calibrated.posteriorBand
                                return .posteriorBand band.target band.alternative
                                  (replay.result.histories.map HistoryResult.posterior)
                              | some .preference =>
                                let points := calibrated.likelihoodEndpoints
                                return .preference (targetPreference calibrated.posteriorBand.target)
                                  (conditioningScope points.1 points.2)
                              | _ => return .calibrated calibrated.batch.mixtureSupport replay.result.conditioningMass
                          | none =>
                            let snapshot := joined.rows.map fun row =>
                              (row.declared.trial, row.truth.row.reading.truthMask, row.physical.row.reading.preservedMask,
                                row.physical.row.reading.recoveredMask, row.classified.row.reading.calls)
                            return .trialsJoined snapshot
                      else return .bundleAdmitted originals.sources.length originals.genealogies.length
                | some (stage, scenario) =>
                  let original := streamFixture stage scenario
                  let input := if scenario = .staleOriginal then {original with contents := []} else original
                  match checkReferenceStream result stage original.measured input with
                  | .error reason => return .streamRejected reason
                  | .ok checked =>
                    let trials := checked.decoded.val.trials.map (fun trial => (trial.trial, snapshotReading trial.reading))
                    return .streamAdmitted trials checked.decoded.val.upstream
            else return .ancestryAdmitted warrant.decoded.val.entries.length
  result.toOption.join

#guard decide (lineageReplay .exact = some (.admitted [.fit, .withheld] ["held-deposit"]))
#guard decide (lineageReplay .missing = some (.rejected .rosterMismatch))
#guard decide (lineageReplay .reordered = some (.rejected (.acquisitionMismatch "fit-specimen")))
#guard decide (lineageReplay .reusedGenealogy = some (.rejected .reusedOriginal))
#guard decide (lineageReplay .foreignGenealogy = some (.rejected (.genealogyMismatch "held-specimen")))
#guard decide (lineageReplay .changedActiveReading = some (.rejected .activeAcquisitionMismatch))
#guard decide (lineageReplay .exposedSource = some (.rejected .withheldSourceExposure))
#guard decide (lineageReplay .exposedFamily = some (.rejected .withheldFamilyExposure))
#guard decide (lineageReplay .exact (some .exact) = some (.ancestryAdmitted 2))
#guard decide (lineageReplay .exact (some .specimen) = some (.ancestryRejected .sharedRoot))
#guard decide (lineageReplay .exact (some .crop) = some (.ancestryRejected .sharedRoot))
#guard decide (lineageReplay .exact (some .site) = some (.ancestryRejected .sharedRoot))
#guard decide (lineageReplay .exact (some .exposed) = some (.ancestryRejected .sharedRoot))
#guard decide (lineageReplay .exact (some .missing) = some (.ancestryRejected .rosterMismatch))
#guard decide (lineageReplay .exact (some .reordered) = some (.ancestryRejected (.lineageMismatch "fit-specimen")))
#guard decide (lineageReplay .exact (some .foreignRegister) = some (.ancestryRejected .registerMismatch))
#guard decide (lineageReplay .exact (some .staleWarrant) = some (.ancestryRejected .originalMismatch))

private def referenceReplay (check : ReferenceControl) : Option LineageResult :=
  lineageReplay .exact (some .exact) (some check)

#guard decide (referenceReplay .exact = some (.referenceAdmitted (1 / 20) 16 [.processBlank, .reference]))
#guard decide (referenceReplay .wrongAssay = some (.referenceRejected .assayMismatch))
#guard decide (referenceReplay .foreignRegime = some (.referenceRejected .assayMismatch))
#guard decide (referenceReplay .foreignPlan = some (.referenceRejected .planMismatch))
#guard decide (referenceReplay .wrongPrecision = some (.referenceRejected .rejectedPlan))
#guard decide (referenceReplay .missingFamily = some (.referenceRejected .referenceFamilyMismatch))
#guard decide (referenceReplay .duplicateTrial = some (.referenceRejected .invalidPlan))
#guard decide (referenceReplay .reusedGenealogy = some (.referenceRejected .reusedSource))
#guard decide (referenceReplay .exposedGenealogy = some (.referenceRejected .sourceExposure))
#guard decide (referenceReplay .exposedFamily = some (.referenceRejected .familyExposure))

private def streamReplay (stage : ReferenceStage) (control : StreamControl) : Option LineageResult :=
  lineageReplay .exact (some .exact) (some .exact) (some (stage, control))

#guard decide (streamReplay .reference .exact = some (.streamAdmitted
  [("reference", .truth (some 3)), ("blank", .truth (some 0))] [(ancestryRoot "c").digest]))
#guard decide (streamReplay .reference .nullTruth = some (.streamAdmitted
  [("reference", .truth none), ("blank", .truth (some 0))] [(ancestryRoot "c").digest]))
#guard decide (streamReplay .taphonomy .exact = some (.streamAdmitted
  [("reference", .physical (some 1) none), ("blank", .physical (some 0) (some 0))] [(ancestryRoot "d").digest]))
#guard decide (streamReplay .classification .exact = some (.streamAdmitted
  [("reference", .calls [.unreported, .negative]), ("blank", .calls [.unknown, .negative])] [(ancestryRoot "e").digest]))
#guard decide (streamReplay .reference .staleOriginal = some (.streamRejected .originalMismatch))
#guard decide (streamReplay .reference .foreignStream = some (.streamRejected .wrongStream))
#guard decide (streamReplay .reference .wrongRole = some (.streamRejected .rejectedStream))
#guard decide (streamReplay .reference .wrongMethod = some (.streamRejected .wrongMethod))
#guard decide (streamReplay .reference .missingTrial = some (.streamRejected .trialMismatch))
#guard decide (streamReplay .reference .duplicateTrial = some (.streamRejected .trialMismatch))
#guard decide (streamReplay .reference .foreignFamily = some (.streamRejected .trialMismatch))
#guard decide (streamReplay .reference .zeroEffort = some (.streamRejected .effortMismatch))
#guard decide (streamReplay .reference .reusedUpstream = some (.streamRejected .invalidUpstream))

private def bundleReplay (check : BundleControl) : Option LineageResult :=
  lineageReplay .exact (some .exact) (some .exact) (bundle := some check)

#guard decide (bundleReplay .exact = some (.bundleAdmitted 8 2))
#guard decide (bundleReplay .missingParent = some (.bundleRejected (.upstream .reference)))
#guard decide (bundleReplay .staleParent = some (.bundleRejected (.upstream .reference)))
#guard decide (bundleReplay .swappedGenealogy = some (.bundleRejected .genealogy))
#guard decide (bundleReplay .sharedParent = some (.bundleRejected .repeatedSource))
#guard decide (bundleReplay .exposedParent = some (.bundleRejected .exposedSource))
#guard decide (bundleReplay .repeatedDevice = some (.bundleRejected .repeatedAcquisition))

private def trialsReplay (check : BundleControl) : Option LineageResult :=
  lineageReplay .exact (some .exact) (some .exact) (bundle := some check) (join := true)

#guard decide (trialsReplay .exact = some (.trialsJoined [
  ("blank", some 0, some 0, some 0, [.unknown, .negative]),
  ("reference", some 3, some 1, none, [.unreported, .negative])]))
#guard decide (trialsReplay .unknownBlank = some (.trialsRejected .missingKnownBlank))
#guard decide (trialsReplay .falseBlank = some (.trialsRejected (.blankConflict "blank")))
#guard decide (trialsReplay .missingReference = some (.trialsRejected .missingNonzeroReference))
#guard decide (trialsReplay .outsideTruth = some (.trialsRejected (.unknownTruth "reference")))
#guard decide (trialsReplay .inconsistentPhysical = some (.trialsRejected (.physicalConflict "reference")))

private def supportReplay (bundle : BundleControl) : Option LineageResult :=
  let reference := if bundle = .unresolvedTruth then ReferenceControl.unresolvedTrial else .exact
  lineageReplay .exact (some .exact) (some reference) (bundle := some bundle) (join := true)
    (analysis := some .paths)

#guard decide (supportReplay .exact = some (.trialSupport
  [("blank", some 0, [(0, 1)]), ("reference", some 3, [(3, 1)])] []))
#guard decide (supportReplay .coarsenedCalls = some (.trialSupport
  [("blank", some 0, [(0, 1)]), ("reference", some 3, [(3, 3)])] []))
#guard decide (supportReplay .unresolvedTruth = some (.trialSupport
  [("blank", some 0, [(0, 1)]), ("reference", some 3, [(3, 1)]), ("uncertain", none, [(0, 1), (3, 3)])] []))
#guard decide (supportReplay .impossiblePath = some (.trialSupport
  [("blank", some 0, [(0, 1)]), ("reference", some 3, [])] ["reference"]))

private def countsReplay (bundle : BundleControl) : Option LineageResult :=
  let reference := if bundle = .unresolvedTruth then ReferenceControl.unresolvedTrial else .exact
  lineageReplay .exact (some .exact) (some reference) (bundle := some bundle) (join := true)
    (analysis := some .counts)

#guard decide (countsReplay .exact = some (.eventCounts
  ⟨1, 1, 0⟩ ⟨1, 0, 1⟩ [.outsideTruth, .certainHit] []))
#guard decide (countsReplay .coarsenedCalls = some (.eventCounts
  ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ [.outsideTruth, .ambiguous] []))
#guard decide (countsReplay .unresolvedTruth = some (.eventCounts
  ⟨2, 1, 0⟩ ⟨2, 0, 1⟩ [.outsideTruth, .certainHit, .unresolvedTruth] []))
#guard decide (countsReplay .impossiblePath = some (.eventCounts
  ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ [.outsideTruth, .incompatible] ["reference"]))

private def calibrationEventReplay (bundle : BundleControl) : Option LineageResult :=
  let reference := if bundle = .unresolvedTruth then ReferenceControl.unresolvedTrial else .exact
  lineageReplay .exact (some .exact) (some reference) (bundle := some bundle) (join := true)
    (analysis := some .event)

#guard decide (calibrationEventReplay .exact = some (.eventReplay
  ⟨1, 1, 0⟩ (1 / 160) (1 / 4, 1 / 4) (409 / 65536, 1) (0, 1) []))
#guard decide (calibrationEventReplay .coarsenedCalls = some (.eventReplay
  ⟨1, 0, 0⟩ (1 / 160) (1 / 4, 1 / 4) (0, 1) (0, 1) []))
#guard decide (calibrationEventReplay .unresolvedTruth = some (.eventReplay
  ⟨2, 1, 0⟩ (1 / 160) (1 / 4, 1 / 4) (205 / 65536, 1) (0, 1) []))
#guard decide (calibrationEventReplay .impossiblePath = some (.eventReplay
  ⟨1, 0, 0⟩ (1 / 160) (1 / 4, 1 / 4) (0, 1) (0, 1) ["reference"]))

private def calibrationBatchReplay (bundle : BundleControl) : Option LineageResult :=
  let reference := if bundle = .unresolvedTruth then ReferenceControl.unresolvedTrial else .exact
  lineageReplay .exact (some .exact) (some reference) (bundle := some bundle) (join := true)
    (analysis := some .batch)

#guard decide (calibrationBatchReplay .exact = some (.eventBatch (1 / 160) [
  ([.positive, .negative], ⟨1, 0, 1⟩, (0, 65127 / 65536)),
  ([.positive], ⟨1, 0, 1⟩, (0, 65127 / 65536)),
  ([.negative], ⟨1, 0, 1⟩, (0, 65127 / 65536)),
  ([.unreported], ⟨1, 1, 0⟩, (409 / 65536, 1))] []))
#guard decide (calibrationBatchReplay .coarsenedCalls = some (.eventBatch (1 / 160) [
  ([.positive, .negative], ⟨1, 0, 0⟩, (0, 1)),
  ([.positive], ⟨1, 0, 0⟩, (0, 1)),
  ([.negative], ⟨1, 0, 0⟩, (0, 1)),
  ([.unreported], ⟨1, 0, 0⟩, (0, 1))] []))
#guard decide (calibrationBatchReplay .unresolvedTruth = some (.eventBatch (1 / 160) [
  ([.positive, .negative], ⟨2, 0, 1⟩, (0, 65331 / 65536)),
  ([.positive], ⟨2, 0, 1⟩, (0, 65331 / 65536)),
  ([.negative], ⟨2, 0, 1⟩, (0, 65331 / 65536)),
  ([.unreported], ⟨2, 1, 0⟩, (205 / 65536, 1))] []))
#guard (match calibrationBatchReplay .impossiblePath with
  | some (.eventBatch _ events ["reference"]) => events.length == 4
  | _ => false)

private def calibrationStudyReplay (bundle : BundleControl) (analysis : ReferenceAnalysis)
    (claim : Option (String × String) := none) (observationCall : String := "positive")
    (assayText : String := assayOriginal) (historyPriors : String × String := ("1/2", "1/2")) : Option LineageResult :=
  let reference := if bundle = .replicatedPositive ∨ bundle = .replicatedUnreported then ReferenceControl.replicated
    else .exact
  lineageReplay .exact (some .exact) (some reference) (bundle := some bundle) (join := true)
    (analysis := some analysis) (calibrationClaim := claim) (observationCall := observationCall) (assayText := assayText)
    (historyPriors := historyPriors)

#guard decide (calibrationStudyReplay .exact .support = some (.mixtureSupport (0, 1) []))
#guard decide (calibrationStudyReplay .replicatedPositive .support = some (.mixtureSupport (0, 7171 / 8192) []))
#guard decide (calibrationStudyReplay .replicatedUnreported .support = some (.mixtureSupport (1, 0) []))
#guard decide (calibrationStudyReplay .impossiblePath .support = some (.mixtureSupport (0, 1) ["reference"]))

#guard decide (calibrationStudyReplay .exact .assessment = some (.calibrationSupported (0, 1)))
#guard decide (calibrationStudyReplay .replicatedPositive .assessment = some (.calibrationSupported (0, 7171 / 8192)))
#guard decide (calibrationStudyReplay .replicatedUnreported .assessment = some (.calibrationEmpty (1, 0)))
#guard decide (calibrationStudyReplay .impossiblePath .assessment = some (.calibrationIncompatible ["reference"]))

#guard decide (calibrationStudyReplay .exact .calibrated (some ("0/1", "1/1")) =
  some (.calibrated (0, 1) (5 / 32)))
#guard decide (calibrationStudyReplay .replicatedPositive .calibrated (some ("0/1", "7171/8192")) =
  some (.calibrated (0, 7171 / 8192) (5 / 32)))
#guard decide (calibrationStudyReplay .exact .calibrated =
  some (.calibrationRejected (.staleSupport (1 / 2, 7 / 8) (0, 1))))
#guard decide (calibrationStudyReplay .replicatedUnreported .calibrated =
  some (.calibrationRejected (.emptySupport (1, 0))))
#guard decide (calibrationStudyReplay .impossiblePath .calibrated =
  some (.calibrationRejected (.incompatibleTrials ["reference"])))

private def zeroLowerAssay : String :=
  (assayOriginal.replace r#""1/2", "1/4""# r#""0/1", "1/4""#).replace
    r#""1/4", "1/2""# r#""3/4", "1/2""#

private def zeroUpperAssay : String :=
  (assayOriginal.replace r#""1/2", "1/4""# r#""1/2", "0/1""#).replace
    r#""1/4", "1/2""# r#""1/4", "3/4""#

#guard decide (calibrationStudyReplay .exact .likelihood (some ("0/1", "1/1")) =
  some (.likelihoodEndpoints ⟨0, 3 / 8, 1 / 8, 3 / 16, 1 / 16⟩ ⟨1, 3 / 16, 1 / 16, 3 / 32, 1 / 32⟩))
#guard decide (calibrationStudyReplay .replicatedPositive .likelihood (some ("0/1", "7171/8192")) =
  some (.likelihoodEndpoints ⟨0, 3 / 8, 1 / 8, 3 / 16, 1 / 16⟩
    ⟨7171 / 8192, 27639 / 131072, 9213 / 131072, 27639 / 262144, 9213 / 262144⟩))
#guard decide (calibrationStudyReplay .exact .likelihood (some ("0/1", "1/1")) "unknown" =
  some (.likelihoodEndpoints ⟨0, 1, 1, 1 / 2, 1 / 2⟩ ⟨1, 1, 1, 1 / 2, 1 / 2⟩))
#guard (match calibrationStudyReplay .exact .likelihood (some ("0/1", "1/1")) "positive" zeroLowerAssay with
  | some (.likelihoodEndpoints lower upper) =>
    decide (lower.conditioning = 0 ∧ upper.conditioning = 1 / 8) &&
      !lower.positiveConditioning && upper.positiveConditioning
  | _ => false)

#guard decide (calibrationStudyReplay .exact .conditioning (some ("0/1", "1/1")) =
  some (.conditioning .throughout))
#guard decide (calibrationStudyReplay .replicatedPositive .conditioning (some ("0/1", "7171/8192")) =
  some (.conditioning .throughout))
#guard decide (calibrationStudyReplay .exact .conditioning (some ("0/1", "1/1")) "positive" zeroLowerAssay =
  some (.conditioning .zeroLower))
#guard decide (calibrationStudyReplay .exact .conditioning (some ("0/1", "1/1")) "positive" zeroUpperAssay =
  some (.conditioning .zeroUpper))
#guard decide (
  let point : LikelihoodPoint := ⟨1 / 2, 1, 1, 1 / 2, 1 / 2⟩
  conditioningScope point point = .throughout ∧ blend point.fraction point.fraction (1 / 3) = point.fraction)

private def posteriorStudyReplay (observed : String) (assayText : String := assayOriginal) : Option (ℚ × ℚ) := do
  let .likelihoodEndpoints lower upper ← calibrationStudyReplay .exact .likelihood
    (some ("0/1", "1/1")) observed assayText | none
  targetPosteriorBounds lower upper

#guard decide (posteriorStudyReplay "negative" = some (7 / 20, 5 / 12))
#guard decide (posteriorStudyReplay "unknown" = some (1 / 2, 1 / 2))
#guard decide (posteriorStudyReplay "positive" zeroLowerAssay = some (3 / 4, 3 / 4))
#guard decide (posteriorStudyReplay "positive" zeroUpperAssay = some (3 / 4, 3 / 4))
#guard (match calibrationStudyReplay .exact .likelihood (some ("0/1", "1/1")) "negative" with
  | some (.likelihoodEndpoints lower upper) =>
    decide (lower.targetPosterior? = some (7 / 20) ∧ upper.targetPosterior? = some (5 / 12))
  | _ => false)
#guard decide (targetPosteriorBounds ⟨0, 0, 0, 0, 0⟩ ⟨1, 0, 0, 0, 0⟩ = none)

#guard decide (calibrationStudyReplay .exact .posteriorBand (some ("0/1", "1/1")) "negative" =
  some (.posteriorBand (7 / 20, 5 / 12) (7 / 12, 13 / 20) [37 / 92, 55 / 92]))
#guard decide (calibrationStudyReplay .replicatedPositive .posteriorBand (some ("0/1", "7171/8192")) "negative" =
  some (.posteriorBand (7 / 20, 78857 / 192524) (113667 / 192524, 13 / 20) [37 / 92, 55 / 92]))
#guard decide (calibrationStudyReplay .exact .posteriorBand (some ("0/1", "1/1")) "positive" zeroLowerAssay =
  some (.posteriorBand (3 / 4, 3 / 4) (1 / 4, 1 / 4) [3 / 4, 1 / 4]))
#guard decide (calibrationStudyReplay .exact .posteriorBand (some ("0/1", "1/1")) "unknown" =
  some (.posteriorBand (1 / 2, 1 / 2) (1 / 2, 1 / 2) [1 / 2, 1 / 2]))
#guard decide (calibrationStudyReplay .exact .posteriorBand =
  some (.calibrationRejected (.staleSupport (1 / 2, 7 / 8) (0, 1))))

private def preferenceStudyReplay (observed : String) (historyPriors : String × String := ("1/2", "1/2"))
    (assayText : String := assayOriginal) : Option LineageResult :=
  calibrationStudyReplay .exact .preference (some ("0/1", "1/1")) observed assayText historyPriors

#guard decide (preferenceStudyReplay "positive" = some (.preference .targetAbove .throughout))
#guard decide (preferenceStudyReplay "negative" = some (.preference .targetBelow .throughout))
#guard decide (preferenceStudyReplay "unknown" = some (.preference .equal .throughout))
#guard decide (preferenceStudyReplay "negative" ("3/5", "2/5") = some (.preference .opposite .throughout))
#guard decide (preferenceStudyReplay "negative" ("7/12", "5/12") = some (.preference .boundaryTie .throughout))
#guard decide (preferenceStudyReplay "positive" (assayText := zeroLowerAssay) = some (.preference .targetAbove .zeroLower))

private def originalStudyFixture (bundle : BundleControl := .exact) (reference : ReferenceControl := .exact)
    (claim : Option (String × String) := some ("0/1", "1/1")) (observed : String := "positive")
    (assayText : String := assayOriginal) : OriginalStudyInputs :=
  let heldText := acquisitionOriginal observed
  let held : AcquisitionOriginals := ⟨measured "6" heldText, measured "7" "held specimen genealogy"⟩
  let fitting := fittingOriginal
  let (packet, evidence) := packetFixture observed heldText assayText (some (referenceInput reference))
    claim ("1/2", "1/2")
  let assay := measured "c" assayText
  let register := measured "f" (registerOriginal "withheld")
  let chronology := (measured "e" "selected chronology").measured
  let ancestry := ancestryOriginal fitting held .exact
  { selection := selectOriginal packet evidence, packet, evidence
    registerSelection := ⟨register.measured, chronology, assay.measured⟩
    registerOriginal := register, assayOriginal := assay, acquisitions := [fitting, held]
    exposure := ⟨[], []⟩, ancestryPin := ancestry.measured, ancestryOriginal := ancestry
    references := referenceBundle bundle }

private def studyRefusal (inputs : OriginalStudyInputs) : Option OriginalStudyFailure :=
  match replayOriginalStudy inputs {bytes := 65536} with
  | .ok _ => none
  | .error reason => some reason

#guard (match replayOriginalStudy originalStudyFixture {bytes := 65536} with
  | .error _ => false
  | .ok report => decide (report.observationRole = .withheld ∧ report.mixture = (0, 1) ∧
    report.registered.conditioningMass = 5 / 32 ∧ report.target = (3 / 4, 3 / 4) ∧
    report.alternative = (1 / 4, 1 / 4) ∧ report.conditioning = .throughout ∧ report.preference = .targetAbove))
#guard decide (studyRefusal {originalStudyFixture with packet := {originalStudyFixture.packet with contents := []}}
  = some (.packet .packetMismatch))
#guard decide (studyRefusal {originalStudyFixture with registerOriginal :=
  {originalStudyFixture.registerOriginal with contents := []}} = some (.register .originalMismatch))
#guard decide (studyRefusal {originalStudyFixture with assayOriginal :=
  {originalStudyFixture.assayOriginal with contents := []}} = some (.acquisition .assayMismatch))
#guard decide (studyRefusal {originalStudyFixture with acquisitions := originalStudyFixture.acquisitions.reverse}
  = some (.lineage (.acquisitionMismatch "fit-specimen")))
#guard decide (studyRefusal {originalStudyFixture with ancestryOriginal :=
  {originalStudyFixture.ancestryOriginal with contents := []}} = some (.ancestry .originalMismatch))
#guard decide (studyRefusal (originalStudyFixture (reference := .wrongPrecision))
  = some (.referenceRegistration .rejectedPlan))
#guard decide (studyRefusal (originalStudyFixture .sharedParent) = some (.referenceOriginals .repeatedSource))
#guard decide (studyRefusal (originalStudyFixture (claim := none))
  = some (.calibration (.staleSupport (1 / 2, 7 / 8) (0, 1))))
#guard decide (studyRefusal (originalStudyFixture .impossiblePath)
  = some (.calibration (.incompatibleTrials ["reference"])))

private def studyManifest (selected : OriginalStudySelection)
    (format : String := "geolean-original-assemblage-study/1") : Document :=
  let original := selected.toJson.compress.replace "geolean-original-assemblage-study/1" format
  opaqueFixture (ancestryRoot "1") original

private def selectionRefusal (inputs : OriginalStudyInputs) (pin : SourceIndex) (manifest : Document) :
    Option OriginalStudySelectionFailure :=
  match checkOriginalStudySelection inputs pin manifest {bytes := 65536} with
  | .ok _ => none
  | .error reason => some reason

private def selectedStudyManifest := studyManifest originalStudyFixture.sourceSelection

#guard (match checkOriginalStudySelection originalStudyFixture selectedStudyManifest.measured
    selectedStudyManifest {bytes := 65536} with
  | .ok checked => decide (checked.decoded.val = originalStudyFixture.sourceSelection)
  | .error _ => false)
#guard decide (selectionRefusal originalStudyFixture selectedStudyManifest.measured
  {selectedStudyManifest with contents := []} = some .originalMismatch)
#guard decide (
  let original := studyManifest originalStudyFixture.sourceSelection "geolean-original-assemblage-study/2"
  selectionRefusal originalStudyFixture original.measured original = some .manifestRejected)
#guard decide (selectionRefusal {originalStudyFixture with acquisitions := originalStudyFixture.acquisitions.reverse}
  selectedStudyManifest.measured selectedStudyManifest = some .selectionMismatch)
#guard decide (selectionRefusal {originalStudyFixture with exposure := ⟨[], ["exposed-original-family"]⟩}
  selectedStudyManifest.measured selectedStudyManifest = some .selectionMismatch)
#guard decide (
  let references := originalStudyFixture.references
  let swapped := {originalStudyFixture with references := {references with reference := references.taphonomy}}
  selectionRefusal swapped selectedStudyManifest.measured selectedStudyManifest = some .selectionMismatch)
#guard decide (selectionRefusal {originalStudyFixture with references :=
  {originalStudyFixture.references with genealogies := originalStudyFixture.references.genealogies.reverse}}
  selectedStudyManifest.measured selectedStudyManifest = some .selectionMismatch)

private def selectedStudyRefusal (inputs : OriginalStudyInputs) (manifest : Document) :
    Option SelectedOriginalStudyFailure :=
  match replaySelectedOriginalStudy inputs selectedStudyManifest.measured manifest {bytes := 65536} with
  | .ok _ => none
  | .error reason => some reason

#guard (match replaySelectedOriginalStudy originalStudyFixture selectedStudyManifest.measured
    selectedStudyManifest {bytes := 65536} with
  | .error _ => false
  | .ok reported => decide (reported.manifest = selectedStudyManifest.measured ∧
    reported.sources = originalStudyFixture.sourceSelection ∧ reported.study.mixture = (0, 1) ∧
    reported.study.target = (3 / 4, 3 / 4) ∧ reported.study.preference = .targetAbove))
#guard decide (selectedStudyRefusal {originalStudyFixture with packet := {originalStudyFixture.packet with contents := []}}
  {selectedStudyManifest with contents := []} = some (.selection .originalMismatch))
#guard decide (selectedStudyRefusal {originalStudyFixture with packet := {originalStudyFixture.packet with contents := []}}
  selectedStudyManifest = some (.study (.packet .packetMismatch)))
#guard decide (selectedStudyRefusal {originalStudyFixture with acquisitions := originalStudyFixture.acquisitions.reverse}
  selectedStudyManifest = some (.selection .selectionMismatch))
#guard (let inputs := originalStudyFixture (claim := none)
  let manifest := studyManifest inputs.sourceSelection
  match replaySelectedOriginalStudy inputs manifest.measured manifest {bytes := 65536} with
  | .error (.study (.calibration (.staleSupport (lower, upper) _))) => decide (lower = 1 / 2 ∧ upper = 7 / 8)
  | _ => false)

private def studyReport (inputs : OriginalStudyInputs) : Option Json :=
  let manifest := studyManifest inputs.sourceSelection
  (replaySelectedOriginalStudy inputs manifest.measured manifest {bytes := 65536}).toOption.map
    SelectedOriginalStudyResult.toJson

private def jsonField (root : Json) (keys : List String) : Option Json :=
  keys.foldlM (fun head key => (head.getObjVal? key).toOption) root

private def reportField (inputs : OriginalStudyInputs) (keys : List String) : Option String :=
  (studyReport inputs >>= fun report => jsonField report keys).map Json.compress

#guard reportField originalStudyFixture ["format"] == some "\"geolean-original-assemblage-study-result/1\""
#guard reportField originalStudyFixture ["manifest"] == some (pinValue selectedStudyManifest.measured).compress
#guard (do
  let report ← studyReport originalStudyFixture
  let sources ← jsonField report ["sources"]
  return decide (decodeBytes decodeOriginalStudySelection sources.compress.toUTF8.data.toList {bytes := 65536}
    = some originalStudyFixture.sourceSelection)).getD false
#guard reportField (originalStudyFixture (observed := "unknown")) ["registered", "observation", "calls"] ==
  some (toJson (["unknown", "negative"] : List String)).compress
#guard (do
  let report ← studyReport originalStudyFixture
  let entries ← (← jsonField report ["registered", "histories"]).getArr?.toOption
  let target ← entries[0]?
  let alternative ← entries[1]?
  return entries.size == 2 &&
    (jsonField target ["id"]).map Json.compress == some "\"target\"" &&
    (jsonField alternative ["id"]).map Json.compress == some "\"alternative\"" &&
    (jsonField target ["posterior"]).map Json.compress == some "\"3/4\"" &&
    (jsonField alternative ["posterior"]).map Json.compress == some "\"1/4\"").getD false
#guard (do
  let report ← studyReport (originalStudyFixture (assayText := zeroLowerAssay))
  let endpoints ← (← jsonField report ["likelihood_endpoints"]).getArr?.toOption
  let lower ← endpoints[0]?
  let upper ← endpoints[1]?
  return (jsonField lower ["conditioning_mass"]).map Json.compress == some "\"0/1\"" &&
    (jsonField lower ["target_posterior"]).map Json.compress == some "null" &&
    (jsonField upper ["target_posterior"]).map Json.compress == some "\"3/4\"" &&
    (jsonField report ["conditioning"]).map Json.compress == some "\"zero-lower-endpoint\"" &&
    (jsonField report ["preference"]).map Json.compress == some "\"target-above-one-half\"").getD false

#guard decide (upperTailNumerator 3 2 2 3 = 44)
#guard decide (upperTail 3 0 2 3 = 1)
#guard decide (upperTail 0 0 2 3 = 1 ∧ upperTail 0 1 2 3 = 0)
#guard decide (upperTail 3 1 0 7 = 0 ∧ upperTail 3 3 7 0 = 1)
#guard decide (upperTail 3 4 7 0 = 0)
#guard upperTailAtMost 3 2 2 3 (44 / 125)
#guard !(upperTailAtMost 3 2 2 3 (43 / 125))
#guard decide (upperTailNumerator 4 2 2 3 = 328 ∧
  upperTailNumerator 4 2 2 3 = 2 * upperTailNumerator 3 1 2 3 + 3 * upperTailNumerator 3 2 2 3)
#guard decide (upperTail 4 2 2 3 = (2 / 5) * upperTail 3 1 2 3 + (3 / 5) * upperTail 3 2 2 3)
#guard decide (upperTail 1 1 2 3 = 2 / 5 ∧ upperTail 1 2 2 3 = 0)
#guard decide (upperTail 4 4 7 0 = 1 ∧ upperTail 4 5 7 0 = 0 ∧ upperTail 4 1 0 7 = 0)
#guard (List.range 8).all (fun weight =>
  decide (upperTail 5 3 weight (8 - weight) ≤ upperTail 5 3 (weight + 1) (8 - (weight + 1))))
#guard decide (upperTail 5 3 0 8 = 0 ∧ upperTail 5 3 8 0 = 1)
#guard (List.range 6).all (fun cutoff =>
  decide (upperTail 5 (cutoff + 1) 3 5 ≤ upperTail 5 cutoff 3 5))

private def initialBracket : DyadicBracket 5 3 3 (1 / 10) :=
  initialDyadicBracket (by decide) (by decide) (by norm_num) (by norm_num)

private def registeredRiskBracket : DyadicBracket 1 1 16 (1 / 160) :=
  initialDyadicBracket (by decide) (by decide) (by norm_num) (by norm_num)

private theorem calibrationGridKernelIndex : registeredRiskBracket.finish.low = 409 := by decide +kernel

#guard decide (initialBracket.low = 0 ∧ initialBracket.high = 8)
#guard dyadicTailAtMost 5 3 3 (1 / 10) initialBracket.low
#guard !(dyadicTailAtMost 5 3 3 (1 / 10) initialBracket.high)
#guard (List.range 9).all (fun point => !(dyadicTailAtMost 5 0 3 (1 / 10) point))
#guard decide (
  let fine : DyadicBracket 5 5 32 (99 / 100) :=
    initialDyadicBracket (by decide) (by decide) (by norm_num) (by norm_num)
  fine.low = 0 ∧ fine.high = 4294967296)

#guard decide (initialBracket.finish.low = 1 ∧ initialBracket.finish.high = 2)
#guard (List.range 9).all (fun point =>
  dyadicTailAtMost 5 3 3 (1 / 10) point == decide (point ≤ initialBracket.finish.low))
#guard decide (
  let equalRisk : DyadicBracket 3 2 2 (5 / 32) :=
    initialDyadicBracket (by decide) (by decide) (by norm_num) (by norm_num)
  equalRisk.finish.low = 1 ∧ equalRisk.finish.high = 2)
#guard decide (
  let fine : DyadicBracket 1 1 32 (99 / 100) :=
    initialDyadicBracket (by decide) (by decide) (by norm_num) (by norm_num)
  fine.finish.low = 4252017623 ∧ fine.finish.high = 4252017624)

private def quarterRiskInterval (counts : CalibrationCounts)
    (feasible : counts.hits + counts.exclusions ≤ counts.opportunities) :
    CalibrationEventInterval counts 3 (1 / 4) :=
  calibrationEventInterval counts feasible (by norm_num) (by norm_num)

#guard decide (
  let interval := quarterRiskInterval ⟨4, 2, 2⟩ (by decide)
  interval.lower = 1 / 8 ∧ interval.upper = 7 / 8)
#guard decide (
  let interval := quarterRiskInterval ⟨4, 3, 1⟩ (by decide)
  interval.lower = 3 / 8 ∧ interval.upper = 1)
#guard decide (
  let interval := quarterRiskInterval ⟨4, 0, 4⟩ (by decide)
  interval.lower = 0 ∧ interval.upper = 3 / 8)
#guard (
  let interval := quarterRiskInterval ⟨0, 0, 0⟩ (by decide)
  match interval.hits, interval.exclusions with
  | .noHits _, .noHits _ => decide (interval.lower = 0 ∧ interval.upper = 1)
  | _, _ => false)

private def calibrationRiskSnapshot (assay : Assay) : List ℕ × ℚ :=
  let roster := calibrationEventRoster assay
  (roster.map (fun event => event.response.truth), calibrationPerBoundRisk (1 / 20) roster.length)

#guard (originalResponse assayOriginal).map calibrationRiskSnapshot == some ([3, 3, 3, 3], 1 / 160)
#guard ((originalResponse assayOriginal).map (fun assay =>
  calibrationRiskSnapshot {assay with assemblages := assay.assemblages.take 1})) == some ([], 1 / 20)
#guard (do
  let assay ← originalResponse assayOriginal
  let second ← assay.assemblages.find? (fun response => response.truth == 3)
  return calibrationRiskSnapshot {assay with assemblages := {second with truth := 1} :: assay.assemblages})
    == some ([1, 1, 1, 1, 3, 3, 3, 3], 1 / 320)
#guard decide ((8 : ℚ) * calibrationPerBoundRisk (1 / 20) 4 = 1 / 20)

#guard decide (eventParameterSupport (0, 1) (1 / 4, 3 / 4) (3 / 8, 1 / 2) = (1 / 4, 1 / 2))
#guard decide (eventParameterSupport (0, 1) (3 / 4, 1 / 4) (3 / 8, 1 / 2) = (1 / 2, 3 / 4))
#guard decide (eventParameterSupport (1 / 4, 5 / 8) (1 / 2, 1 / 2) (3 / 8, 1 / 2) = (1 / 4, 5 / 8))
#guard decide (
  let conflict := eventParameterSupport (0, 1) (1 / 2, 1 / 2) (0, 1 / 4)
  conflict.2 < conflict.1)
#guard decide (eventParameterSupport (3 / 8, 7 / 8) (1 / 4, 3 / 4) (3 / 8, 1 / 2) = (3 / 8, 1 / 2))
#guard decide (eventParameterSupport (0, 1) (1 / 4, 3 / 4) (1 / 2, 1 / 2) = (1 / 2, 1 / 2))
#guard ((selectedResponse assayOriginal).map (fun response =>
  let event := (CalibrationSelector.taxonCall 0 .positive).paths response
  eventParameterSupport (0, 1) (eventEndmembers event) (5 / 16, 7 / 16))) == some (1 / 4, 3 / 4)

#print axioms callsMatch_exact
#print axioms observed_unreported
#print axioms observed_negative
#print axioms observed_unknown
#print axioms compatiblePaths_exact
#print axioms assemblageLikelihood_compatible_sum
#print axioms probability_bounds
#print axioms decodePath_admitted
#print axioms decodeAssemblage_admitted
#print axioms decodeAssay_admitted
#print axioms AdmittedPath.probability_bounds
#print axioms AdmittedAssemblage.probability_total
#print axioms AdmittedAssemblage.likelihood_bounds
#print axioms decodeAtom_admitted
#print axioms decodeHistory_admitted
#print axioms decodeValidPacket_admitted
#print axioms AdmittedAtom.exact_response
#print axioms AdmittedHistory.likelihood_bounds
#print axioms AdmittedPacket.normalized_replay
#print axioms decodeReplay_normalized
#print axioms CheckedOriginalReplay.evidence_binds
#print axioms CheckedOriginalReplay.distinct_roles
#print axioms CheckedOriginalReplay.replay_exact
#print axioms CheckedOriginalReplay.normalized
#print axioms CheckedAcquisition.original_support
#print axioms CheckedAcquisition.original_assay
#print axioms CheckedObservationRegister.fit_enrolled
#print axioms RegisteredAcquisition.exact_source
#print axioms CheckedObservationLineage.withheld_disjoint
#print axioms CheckedObservationLineage.active_enrolled
#print axioms CheckedSpecimenAncestry.withheld_roots_disjoint
#print axioms CheckedSpecimenAncestry.original_roster
#print axioms CheckedReferenceRegistration.reference_disjoint
#print axioms CheckedReferenceRegistration.reference_scope
#print axioms CheckedReferenceStream.trial_support
#print axioms CheckedDigestRoster.bound
#print axioms CheckedReferenceOriginals.source_separation
#print axioms JointReferenceTrial.blank_truth
#print axioms JointReferenceTrial.known_truth_supported
#print axioms JointReferenceTrial.recovery_within_preservation
#print axioms CheckedReferenceTrials.blank_present
#print axioms maskAdmits_exact
#print axioms JointReferenceTrial.compatiblePaths_exact
#print axioms JointReferenceTrial.compatibleResponses_exact
#print axioms CheckedReferenceTrials.incompatible_exact
#print axioms decodeAssemblage_path_roster
#print axioms calibrationEvents_exact
#print axioms calibrationEvents_unique
#print axioms calibrationEvent_weight_bounds
#print axioms JointReferenceTrial.unresolved_truth_status
#print axioms JointReferenceTrial.certain_hit
#print axioms JointReferenceTrial.certain_exclusion
#print axioms countStatuses_sound
#print axioms upperTailNumerator_zeroCutoff
#print axioms upperTailNumerator_le_total
#print axioms upperTailAtMost_exact
#print axioms upperTailNumerator_succ
#print axioms upperTail_succ
#print axioms upperTail_antitone_cutoff
#print axioms upperTail_zeroCutoff
#print axioms upperTail_monotone_success
#print axioms upperTail_zeroSuccess
#print axioms upperTail_fullSuccess
#print axioms dyadicTailAtMost_exact
#print axioms dyadicTailAtMost_zeroCutoff
#print axioms initialDyadicBracket
#print axioms dyadicTailAtMost_downward
#print axioms DyadicBracket.finish
#print axioms AdjacentDyadicBracket.greatest
#print axioms calibrationGridKernelIndex
#print axioms DyadicLowerMass.unit
#print axioms invertLowerMass_zero
#print axioms DyadicLowerMass.greatest
#print axioms CalibrationEventInterval.unit
#print axioms calibrationEventRoster_exact
#print axioms calibrationPerBoundRisk_valid
#print axioms calibrationPerBoundRisk_budget
#print axioms calibrationPerBoundRisk_exact
#print axioms eventParameterSupport_exact
#print axioms eventParameterSupport_feasible
#print axioms CalibrationEventReplay.exact_event
#print axioms CalibrationEventReplay.counts_feasible
#print axioms CalibrationEventReplay.restrict_exact
#print axioms replayOriginalCalibrationBatch
#print axioms CalibrationBatch.incompatible_exact
#print axioms CalibrationBatch.event_count_exact
#print axioms CalibrationBatch.risk_budget
#print axioms intersectCalibrationEvents_exact
#print axioms CalibrationBatch.mixtureSupport_exact
#print axioms CalibrationBatch.mixtureSupport_feasible
#print axioms CalibrationAssessment.band_exact
#print axioms CalibrationBatch.assess_supported_iff
#print axioms CalibrationBatch.assess_fraction_iff
#print axioms checkCalibratedOriginal
#print axioms CheckedCalibratedOriginal.normalized_at_registered_fraction
#print axioms assemblageLikelihood_affine
#print axioms historyLikelihood_affine
#print axioms likelihoodAt_affine
#print axioms conditioningAt_affine
#print axioms likelihoodAt_registered
#print axioms fraction_as_blend
#print axioms likelihoodAt_masses_nonnegative
#print axioms conditioningScope_exact
#print axioms CheckedCalibratedOriginal.endpoint_mass_nonnegative
#print axioms CheckedCalibratedOriginal.conditioning_scope_nonempty
#print axioms targetPosteriorBounds_attained
#print axioms LikelihoodPoint.interpolate_conditioning
#print axioms targetPosteriorBounds_sound
#print axioms OriginalPosteriorBand.encloses
#print axioms CheckedCalibratedOriginal.posteriorBand
#print axioms CheckedCalibratedOriginal.posterior_enclosed
#print axioms CheckedCalibratedOriginal.registered_posterior_enclosed
#print axioms targetPreference_matches
#print axioms PreferenceStatus.uniform_sound
#print axioms OriginalPosteriorBand.uniform_preference
#print axioms OriginalPosteriorBand.opposite_witnesses
#print axioms checkOriginalStudy
#print axioms CheckedOriginalStudy.selected_originals
#print axioms CheckedOriginalStudy.result_sound
#print axioms checkOriginalStudySelection
#print axioms CheckedOriginalStudySelection.decoded_exact
#print axioms checkSelectedOriginalStudy
#print axioms CheckedSelectedOriginalStudy.result_sources
#print axioms CheckedSelectedOriginalStudy.result_sound
#print axioms replaySelectedOriginalStudy_selection_refusal
#print axioms CheckedSelectedOriginalStudy.report_exact_sources

end GeoLean.AssemblageObservationCoarseningFixture
