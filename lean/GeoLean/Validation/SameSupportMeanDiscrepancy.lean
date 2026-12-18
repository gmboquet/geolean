import GeoLean.Analysis
import GeoLean.Dynamics.RegimeWindowStatistics
import GeoLean.Numerics.CompartmentContinuousError
import GeoLean.Validation.RegisteredAllowanceCriteria
import GeoLean.Validation.SharedSystematicConsistency

/-! Compare an exact mean of a held law, its continuous model, the physical
quantity, and a released observation on one registered interval. The numerical,
physical-model and measurement bounds have separate premises. -/
namespace GeoLean.Validation.SameSupportMeanDiscrepancy

open MeasureTheory Set
open scoped BigOperators
open GeoLean.Dynamics.RegimeWindowStatistics (integralMean)
open GeoLean.Numerics.CompartmentContinuousError (outlet_mean_bound)
open RegisteredAllowanceCriteria (Scope)
open SharedSystematicConsistency (Band realBand)

structure Window where
  scope : Scope
  start : ℚ
  finish : ℚ
  positive : start < finish

def Window.duration (window : Window) : ℝ := (window.finish : ℝ) - (window.start : ℝ)

theorem Window.duration_positive (window : Window) : 0 < window.duration := by
  have ordered : (window.start : ℝ) < (window.finish : ℝ) := by exact_mod_cast window.positive
  exact sub_pos.mpr ordered

noncomputable def Window.mean (window : Window) (rate : ℝ → ℝ) : ℝ :=
  integralMean rate (window.start : ℝ) (window.finish : ℝ)

structure Interpretation (window : Window) where
  heldRate : ℝ → ℝ
  continuousRate : ℝ → ℝ
  physicalRate : ℝ → ℝ
  held_integrable : IntervalIntegrable heldRate volume window.start window.finish
  continuous_integrable : IntervalIntegrable continuousRate volume window.start window.finish
  physical_integrable : IntervalIntegrable physicalRate volume window.start window.finish

noncomputable def Interpretation.heldMean {window : Window} (meaning : Interpretation window) : ℝ :=
  window.mean meaning.heldRate

noncomputable def Interpretation.continuousMean {window : Window} (meaning : Interpretation window) : ℝ :=
  window.mean meaning.continuousRate

noncomputable def Interpretation.physicalMean {window : Window} (meaning : Interpretation window) : ℝ :=
  window.mean meaning.physicalRate

/-- Supply the exact partition identity and a separate numerical bound for
 each piece of the one registered support. -/
theorem Interpretation.continuous_error_of_pieces {window : Window} (meaning : Interpretation window)
    {Slab : Type*} (pieces : Finset Slab) (difference duration radius : Slab → ℝ) (numerical : ℚ)
    (exactSupport : meaning.continuousMean - meaning.heldMean =
      (∑ i ∈ pieces, difference i) / window.duration)
    (each : ∀ i ∈ pieces, |difference i| ≤ duration i * radius i)
    (ceiling : (∑ i ∈ pieces, (duration i / window.duration) * radius i) ≤ (numerical : ℝ)) :
    |meaning.continuousMean - meaning.heldMean| ≤ (numerical : ℝ) :=
  (outlet_mean_bound pieces difference duration radius window.duration meaning.continuousMean meaning.heldMean
    window.duration_positive exactSupport each).trans ceiling

/-- The instrument report and actual gauge trace belong to the observation
window. The clock correction relates its actual mean to the nominal target. -/
structure Observation (actual : Window) where
  reportedMean : ℝ
  actualRate : ℝ → ℝ
  actual_integrable : IntervalIntegrable actualRate volume actual.start actual.finish

noncomputable def Observation.actualMean {actual : Window} (observation : Observation actual) : ℝ :=
  actual.mean observation.actualRate

/-- Interval endpoints are added in the same direction. -/
def addBand (left right : Band) : Band := (left.1 + right.1, left.2 + right.2)

/-- Subtract using the opposing endpoints. -/
def differenceBand (left right : Band) : Band := (left.1 - right.2, left.2 - right.1)

private theorem addBand_mem {a b : ℝ} {left right : Band}
    (memberLeft : a ∈ realBand left) (memberRight : b ∈ realBand right) :
    a + b ∈ realBand (addBand left right) := by
  simp only [realBand, Set.mem_Icc, addBand, Rat.cast_add]
  exact ⟨add_le_add memberLeft.1 memberRight.1, add_le_add memberLeft.2 memberRight.2⟩

theorem differenceBand_mem {a b : ℝ} {left right : Band}
    (memberLeft : a ∈ realBand left) (memberRight : b ∈ realBand right) :
    a - b ∈ realBand (differenceBand left right) := by
  simp only [realBand, Set.mem_Icc, differenceBand, Rat.cast_sub]
  exact ⟨sub_le_sub memberLeft.1 memberRight.2, sub_le_sub memberLeft.2 memberRight.1⟩

theorem Interpretation.continuous_enclosure {window : Window} (meaning : Interpretation window)
    {held : Band} {numerical : ℚ} (enclosed : meaning.heldMean ∈ realBand held)
    (numericalError : |meaning.continuousMean - meaning.heldMean| ≤ (numerical : ℝ)) :
    meaning.continuousMean ∈ realBand (addBand held (-numerical, numerical)) := by
  have result := GeoLean.Analysis.discrepancy_transport meaning.continuousMean meaning.heldMean
    (held.1 : ℝ) (held.2 : ℝ) (numerical : ℝ) numericalError enclosed
  simpa only [realBand, Set.mem_Icc, addBand, Rat.cast_add, Rat.cast_neg, Rat.cast_sub, ← sub_eq_add_neg] using result

def correctedObservation (reported rating clock : Band) : Band := addBand (addBand reported rating) clock

def correctedPrediction (continuous structural : Band) : Band := addBand continuous structural

def correctedDifference (continuum structural reported rating clock : Band) : Band :=
  differenceBand (correctedObservation reported rating clock) (correctedPrediction continuum structural)

/-- The clock term is nominal true mean minus actual true mean. The rating
term is actual true mean minus the reported mean. Either may be signed. -/
theorem Interpretation.corrected_observation {nominal actual : Window} (meaning : Interpretation nominal)
    (observation : Observation actual) {reported rating clock : Band}
    (report : observation.reportedMean ∈ realBand reported)
    (ratingError : observation.actualMean - observation.reportedMean ∈ realBand rating)
    (clockError : meaning.physicalMean - observation.actualMean ∈ realBand clock) :
    meaning.physicalMean ∈ realBand (correctedObservation reported rating clock) := by
  have actualBound := addBand_mem report ratingError
  rw [show observation.reportedMean + (observation.actualMean - observation.reportedMean) =
    observation.actualMean by ring] at actualBound
  have nominalBound := addBand_mem actualBound clockError
  rwa [show observation.actualMean + (meaning.physicalMean - observation.actualMean) =
    meaning.physicalMean by ring] at nominalBound

/-- The structural term is nominal true mean minus continuous model mean. -/
theorem Interpretation.corrected_prediction {nominal : Window} (meaning : Interpretation nominal)
    {continuous structural : Band} (model : meaning.continuousMean ∈ realBand continuous)
    (structuralError : meaning.physicalMean - meaning.continuousMean ∈ realBand structural) :
    meaning.physicalMean ∈ realBand (correctedPrediction continuous structural) := by
  have nominalBound := addBand_mem model structuralError
  rwa [show meaning.continuousMean + (meaning.physicalMean - meaning.continuousMean) =
    meaning.physicalMean by ring] at nominalBound

/-- The residual before applying a structural allowance remains signed. -/
theorem Interpretation.observed_minus_continuous {nominal actual : Window} (meaning : Interpretation nominal)
    (observation : Observation actual) {continuous reported rating clock : Band}
    (model : meaning.continuousMean ∈ realBand continuous)
    (report : observation.reportedMean ∈ realBand reported)
    (ratingError : observation.actualMean - observation.reportedMean ∈ realBand rating)
    (clockError : meaning.physicalMean - observation.actualMean ∈ realBand clock) :
    meaning.physicalMean - meaning.continuousMean ∈
      realBand (differenceBand (correctedObservation reported rating clock) continuous) :=
  differenceBand_mem (meaning.corrected_observation observation report ratingError clockError) model

def minimumSeparation (difference : Band) : ℚ := max 0 (max difference.1 (-difference.2))

theorem minimumSeparation_le_abs {difference : Band} {residual : ℝ}
    (member : residual ∈ realBand difference) : (minimumSeparation difference : ℝ) ≤ |residual| := by
  simp only [minimumSeparation, Rat.cast_max, Rat.cast_zero, Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (member.1.trans (le_abs_self _))
    ((neg_le_neg member.2).trans (neg_le_abs _)))

theorem minimumSeparation_eq_zero_iff (difference : Band) :
    minimumSeparation difference = 0 ↔ difference.1 ≤ 0 ∧ 0 ≤ difference.2 := by
  unfold minimumSeparation
  constructor
  · intro zero
    have upper : max difference.1 (-difference.2) ≤ 0 := (le_max_right _ _).trans_eq zero
    exact ⟨(le_max_left _ _).trans upper, neg_nonpos.mp ((le_max_right _ _).trans upper)⟩
  · rintro ⟨lower, upper⟩
    exact max_eq_left (max_le lower (neg_nonpos.mpr upper))

/-- The signed comparison encloses every pair of individually admitted
means, whether or not the two admit a common nominal physical value. -/
theorem correctedDifference_mem {continuous structural reported rating clock : Band} {predicted observed : ℝ}
    (prediction : predicted ∈ realBand (correctedPrediction continuous structural))
    (observation : observed ∈ realBand (correctedObservation reported rating clock)) :
    observed - predicted ∈ realBand (correctedDifference continuous structural reported rating clock) :=
  differenceBand_mem observation prediction

/-- A positive computed gap disproves the conjunction of the admitted
numerical enclosure and the three directional corrections on this scope. -/
theorem Interpretation.directional_nonseparation {nominal actual : Window} (meaning : Interpretation nominal)
    (observation : Observation actual) {continuous structural reported rating clock : Band}
    (model : meaning.continuousMean ∈ realBand continuous)
    (report : observation.reportedMean ∈ realBand reported)
    (structuralError : meaning.physicalMean - meaning.continuousMean ∈ realBand structural)
    (ratingError : observation.actualMean - observation.reportedMean ∈ realBand rating)
    (clockError : meaning.physicalMean - observation.actualMean ∈ realBand clock) :
    minimumSeparation (correctedDifference continuous structural reported rating clock) = 0 := by
  have member := correctedDifference_mem (meaning.corrected_prediction model structuralError)
    (meaning.corrected_observation observation report ratingError clockError)
  rw [sub_self] at member
  apply (minimumSeparation_eq_zero_iff _).mpr
  exact ⟨by exact_mod_cast member.1, by exact_mod_cast member.2⟩

#print axioms Window.duration_positive
#print axioms Interpretation.continuous_error_of_pieces
#print axioms Interpretation.continuous_enclosure
#print axioms Interpretation.corrected_observation
#print axioms Interpretation.corrected_prediction
#print axioms Interpretation.observed_minus_continuous
#print axioms correctedDifference_mem
#print axioms minimumSeparation_le_abs
#print axioms minimumSeparation_eq_zero_iff
#print axioms Interpretation.directional_nonseparation

end GeoLean.Validation.SameSupportMeanDiscrepancy
