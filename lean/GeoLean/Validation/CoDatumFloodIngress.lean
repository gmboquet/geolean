import GeoLean.Validation.CoDatumFloodComparison

/-! Prepare the exact held-out survey lineage using public originals and
authenticated metadata only. Held-out reading documents are separate
subsequent inputs. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.Wire (Limits)
open SharedBiasOriginals (Document)

structure PublicInputs where
  planSelection : PlanSelection
  plan : Document
  partition : Document
  method : Document
  calibrations : List CalibrationInput
  runSelection : RunSelection
  run : Document
  produced : Document
  releaseSelection : ReleaseSelection
  publication : Document

def PublicInputs.releaseContext (raw : PublicInputs) : ReleaseSelection :=
  let calibrations := raw.calibrations.flatMap (fun basis => (basis.original :: basis.evidence).map Document.measured)
  { raw.releaseSelection with publicEvidence := raw.releaseSelection.publicEvidence ++ calibrations }

structure PreparedSurvey (originals : PublicInputs) (limits : Limits) where
  plan : CheckedPlan originals.planSelection originals.plan limits
  partition : CheckedPartition plan originals.partition
  run : CheckedRun plan originals.runSelection originals.run
  release : CheckedRelease partition run originals.releaseContext originals.publication
  method : CheckedMethod plan originals.method originals.calibrations
  prediction : CheckedPrediction run originals.produced

inductive PreparationFailure
  | plan (code : PlanFailure)
  | partition (code : PartitionFailure)
  | run (code : RunFailure)
  | release (code : ReleaseFailure)
  | method (code : MethodFailure)
  | prediction (code : PredictionFailure)
  deriving DecidableEq, Repr

def prepareSurvey (originals : PublicInputs) (limits : Limits) :
    Except PreparationFailure (PreparedSurvey originals limits) := do
  let plan ← (preflightPlan originals.planSelection originals.plan limits).mapError .plan
  let partition ← (checkPartition plan originals.partition).mapError .partition
  let run ← (checkRun plan originals.runSelection originals.run).mapError .run
  let release ← (admitRelease partition run originals.releaseContext originals.publication).mapError .release
  let method ← (checkMethod plan originals.method originals.calibrations).mapError .method
  let prediction ← (checkPrediction run originals.produced).mapError .prediction
  return ⟨plan, partition, run, release, method, prediction⟩

theorem PreparedSurvey.measured_lineage {originals limits} (checked : PreparedSurvey originals limits) :
    originals.produced.Binds checked.run.decoded.val.identity.output ∧
    checked.release.decoded.val.run = originals.runSelection.original ∧
      checked.release.decoded.val.scope = checked.prediction.decoded.val.scope :=
  ⟨checked.prediction.measured_output.1, checked.release.exact_context.2.2.1,
    checked.release.exact_context.1.trans checked.prediction.run_context.1.symm⟩

#print axioms PreparedSurvey.measured_lineage

end GeoLean.Validation.CoDatumFloodObservation
