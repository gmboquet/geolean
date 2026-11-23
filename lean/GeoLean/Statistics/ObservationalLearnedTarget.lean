import GeoLean.Statistics.InferenceTarget
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Population-indexed observational and held-out predictive targets. -/
namespace GeoLean.Statistics.ObservationalLearnedTarget

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request)
open GeoLean.Statistics.JointProxyInference (Band)
open MeasureTheory

structure Population (Record : Type*) [MeasurableSpace Record] where
  lawOriginal : SourceIndex
  populationOriginal : SourceIndex
  law : Measure Record
  probability : IsProbabilityMeasure law
  support : Set Record
  supported : ∀ᵐ record ∂law, record ∈ support

variable {Record : Type*} [MeasurableSpace Record]

noncomputable def Population.expectation (population : Population Record) (score : Record → ℝ) : ℝ :=
  ∫ record, score record ∂population.law

theorem Population.supported_expectation (population : Population Record) (score : Record → ℝ)
    (integrable : Integrable score population.law) (band : Band)
    (enclosure : ∀ record ∈ population.support, band.Contains (score record)) :
    band.Contains (population.expectation score) := by
  letI := population.probability
  have bounds := population.supported.mono enclosure
  constructor
  · calc
      (band.lower : ℝ) = ∫ _ : Record, (band.lower : ℝ) ∂population.law := by simp
      _ ≤ population.expectation score :=
        integral_mono_ae (integrable_const _) integrable (bounds.mono fun _ value => value.1)
  · calc
      population.expectation score ≤ ∫ _ : Record, (band.upper : ℝ) ∂population.law :=
        integral_mono_ae integrable (integrable_const _) (bounds.mono fun _ value => value.2)
      _ = (band.upper : ℝ) := by simp

structure Observational (Record : Type*) [MeasurableSpace Record] (selected : Request) where
  population : Population Record
  measurementSupport : SourceIndex
  exact_target :
    selected.target = .observational population.lawOriginal population.populationOriginal measurementSupport
  reading : Record → ℝ
  integrable : Integrable reading population.law

noncomputable def Observational.target {selected : Request} (method : Observational Record selected) : ℝ :=
  method.population.expectation method.reading

theorem Observational.enclosed_at_selected_support {selected : Request} (method : Observational Record selected)
    (band : Band) (enclosure : ∀ record ∈ method.population.support, band.Contains (method.reading record)) :
    band.Contains method.target :=
  method.population.supported_expectation method.reading method.integrable band enclosure

structure Learned (Record Feature Response Prediction : Type*) [MeasurableSpace Record] (selected : Request) where
  population : Population Record
  predictorOriginal : SourceIndex
  lossOriginal : SourceIndex
  exact_target : selected.target =
    .learned population.lawOriginal predictorOriginal population.populationOriginal lossOriginal
  features : Record → Feature
  response : Record → Response
  predictor : Feature → Prediction
  loss : Prediction → Response → ℝ
  integrable : Integrable (fun record => loss (predictor (features record)) (response record)) population.law
  partitions : StatisticalProgram.Partitions
  valid_partitions : partitions.Valid
  observed : List SourceIndex
  observed_unique : observed.Nodup
  observed_held_out : ∀ original ∈ observed, original ∈ partitions.heldOut

variable {Feature Response Prediction : Type*} {selected : Request}

def Learned.score (method : Learned Record Feature Response Prediction selected) (record : Record) : ℝ :=
  method.loss (method.predictor (method.features record)) (method.response record)

noncomputable def Learned.risk (method : Learned Record Feature Response Prediction selected) : ℝ :=
  method.population.expectation method.score

theorem Learned.observed_is_protected (method : Learned Record Feature Response Prediction selected)
    {original : SourceIndex} (observed : original ∈ method.observed) :
    original ∈ method.partitions.heldOut ∧
      original ∉ method.partitions.fitting ++ method.partitions.calibration := by
  have held := method.observed_held_out original observed
  exact ⟨held, fun reused => StatisticalProgram.Partitions.held_out_excludes_preparation
    method.valid_partitions reused held⟩

theorem Learned.risk_enclosed_on_evaluation_population (method : Learned Record Feature Response Prediction selected)
    (band : Band) (enclosure : ∀ record ∈ method.population.support, band.Contains (method.score record)) :
    band.Contains method.risk :=
  method.population.supported_expectation method.score method.integrable band enclosure

variable {OtherRecord : Type*} [MeasurableSpace OtherRecord]

/-- Transport needs a separate original law correspondence and an almost
everywhere equality for the selected response or scoring functional. -/
structure Transport (source : Population Record) (destination : Population OtherRecord)
    (sourceScore : Record → ℝ) (destinationScore : OtherRecord → ℝ) where
  original : SourceIndex
  map : OtherRecord → Record
  preserving : MeasurePreserving map destination.law source.law
  same_score : destinationScore =ᵐ[destination.law] fun record => sourceScore (map record)

theorem Transport.preserves_expected_target {source : Population Record} {destination : Population OtherRecord}
    {sourceScore : Record → ℝ} {destinationScore : OtherRecord → ℝ}
    (warrant : Transport source destination sourceScore destinationScore)
    (integrable : Integrable sourceScore source.law) :
    destination.expectation destinationScore = source.expectation sourceScore := by
  unfold Population.expectation
  have measured : AEStronglyMeasurable sourceScore (Measure.map warrant.map destination.law) := by
    rw [warrant.preserving.map_eq]
    exact integrable.aestronglyMeasurable
  calc
    _ = ∫ record, sourceScore (warrant.map record) ∂destination.law :=
      integral_congr_ae warrant.same_score
    _ = ∫ value, sourceScore value ∂Measure.map warrant.map destination.law :=
      (integral_map warrant.preserving.measurable.aemeasurable measured).symm
    _ = _ := by rw [warrant.preserving.map_eq]

#print axioms Observational.enclosed_at_selected_support
#print axioms Learned.observed_is_protected
#print axioms Learned.risk_enclosed_on_evaluation_population
#print axioms Transport.preserves_expected_target

end GeoLean.Statistics.ObservationalLearnedTarget
