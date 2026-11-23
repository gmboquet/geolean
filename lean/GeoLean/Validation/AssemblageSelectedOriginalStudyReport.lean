import GeoLean.Validation.AssemblageSelectedOriginalStudy

/-! Emit the exact bounded original-study result and its selected
source roles. Probabilities are reduced rational strings. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.General.AssemblageLikelihoodSource (Call HistoryResult ReplayResult)
open SharedSystematicConsistency (Band)
open Lean (Json toJson)

private def sourceJson (source : SourceIndex) : Json :=
  Json.mkObj [("sha256", .str source.digest), ("bytes", toJson source.bytes)]

private def sourceListJson (sources : List SourceIndex) : Json :=
  .arr (sources.map sourceJson).toArray

private def streamJson (stream : StudyReferenceStreamPins) : Json :=
  Json.mkObj [("stream", sourceJson stream.stream), ("upstream", sourceListJson stream.upstream)]

def OriginalStudySelection.toJson (selected : OriginalStudySelection) : Json :=
  let acquisitions := selected.acquisitions.map fun row =>
    Json.mkObj [("acquisition", sourceJson row.acquisition), ("genealogy", sourceJson row.genealogy)]
  let exposure := Json.mkObj [
    ("sources", sourceListJson selected.exposedSources), ("families", Lean.toJson selected.exposedFamilies)]
  let references := Json.mkObj [
    ("reference", streamJson selected.reference), ("taphonomy", streamJson selected.taphonomy),
    ("classification", streamJson selected.classification), ("genealogies", sourceListJson selected.referenceGenealogies)]
  Json.mkObj [
    ("format", .str "geolean-original-assemblage-study/1"),
    ("packet", sourceJson selected.packet), ("evidence", sourceListJson selected.evidence),
    ("observation_register", sourceJson selected.register), ("chronology", sourceJson selected.chronology),
    ("assay", sourceJson selected.assay), ("acquisitions", .arr acquisitions.toArray),
    ("ancestry", sourceJson selected.ancestry), ("exposure", exposure), ("references", references)]

private def rationalJson (value : ℚ) : Json :=
  .str (toString value.num ++ "/" ++ toString value.den)

private def bandJson (band : Band) : Json :=
  .arr #[rationalJson band.1, rationalJson band.2]

private def callName : Call → String
  | .positive => "positive"
  | .negative => "negative"
  | .unreported => "unreported"
  | .unknown => "unknown"

private def roleName : ObservationRole → String
  | .fit => "fit"
  | .withheld => "withheld"
  | .tuned => "tuned"

private def conditioningName : ConditioningScope → String
  | .throughout => "throughout"
  | .zeroLower => "zero-lower-endpoint"
  | .zeroUpper => "zero-upper-endpoint"
  | .absent => "absent"

private def preferenceName : PreferenceStatus → String
  | .targetAbove => "target-above-one-half"
  | .targetBelow => "target-below-one-half"
  | .equal => "equal-to-one-half"
  | .opposite => "opposite-endpoint-preferences"
  | .boundaryTie => "boundary-tie"

private def registeredHistoryJson (history : HistoryResult) : Json :=
  Json.mkObj [
    ("id", .str history.id), ("prior", rationalJson history.prior),
    ("likelihood", rationalJson history.likelihood), ("mass", rationalJson history.unnormalizedMass),
    ("posterior", rationalJson history.posterior)]

private def registeredJson (replay : ReplayResult) : Json :=
  let reading := replay.observation
  let observation := Json.mkObj [
    ("sample", .str reading.sample), ("family", .str reading.family), ("event", .str reading.event),
    ("calls", toJson (reading.calls.map callName))]
  Json.mkObj [
    ("taxa", toJson replay.taxa), ("observation", observation),
    ("shared_fraction", rationalJson replay.sharedFraction), ("conditioning_mass", rationalJson replay.conditioningMass),
    ("histories", .arr (replay.histories.map registeredHistoryJson).toArray)]

private def likelihoodPointJson (point : LikelihoodPoint) : Json :=
  Json.mkObj [
    ("shared_fraction", rationalJson point.fraction), ("target_likelihood", rationalJson point.targetLikelihood),
    ("alternative_likelihood", rationalJson point.alternativeLikelihood),
    ("target_mass", rationalJson point.targetMass), ("alternative_mass", rationalJson point.alternativeMass),
    ("conditioning_mass", rationalJson point.conditioning),
    ("target_posterior", (point.targetPosterior?.map rationalJson).getD .null)]

def SelectedOriginalStudyResult.toJson (result : SelectedOriginalStudyResult) : Json :=
  let study := result.study
  Json.mkObj [
    ("format", .str "geolean-original-assemblage-study-result/1"),
    ("manifest", sourceJson result.manifest), ("sources", result.sources.toJson),
    ("observation_role", .str (roleName study.observationRole)), ("registered", registeredJson study.registered),
    ("mixture_interval", bandJson study.mixture),
    ("likelihood_endpoints", .arr #[likelihoodPointJson study.endpoints.1, likelihoodPointJson study.endpoints.2]),
    ("target_posterior", bandJson study.target), ("alternative_posterior", bandJson study.alternative),
    ("conditioning", .str (conditioningName study.conditioning)), ("preference", .str (preferenceName study.preference))]

theorem CheckedSelectedOriginalStudy.report_exact_sources {inputs pin manifest limits}
    (checked : CheckedSelectedOriginalStudy inputs pin manifest limits) :
    checked.result.toJson =
      ({manifest := pin, sources := inputs.sourceSelection, study := checked.study.result} :
        SelectedOriginalStudyResult).toJson := by
  simp only [CheckedSelectedOriginalStudy.result, checked.selection.exact_selection]

#print axioms CheckedSelectedOriginalStudy.report_exact_sources

end GeoLean.Validation.AssemblageObservation
