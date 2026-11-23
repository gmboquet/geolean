import GeoLean.UQ.CoupledModeApproximation
import GeoLean.UQ.CoupledChronologyComponentPosterior

/-! A numerical mode-order approximation uses the same labelled physical
posterior and the same named clocks as the original reconstruction. -/
namespace GeoLean.UQ.CoupledModeApproximationBridge

open MeasureTheory Set
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Direction Contains)
open CalibratedPosteriorMixture (Prior)
open CoupledChronologyOriginals (Registration)
open CoupledHistoryOriginals (World)
open CoupledChronologyMixture (Rows rowsOK)
open CoupledChronologyPosteriorLaw (Family OrderTables orderChecks)
open CoupledChronologyComponentMeasure
open CoupledModeApproximation

variable {n : ℕ} {q : Registration} {lookup : String → String → Option (World n)} {rows : Rows}

def originalBands (q : Registration) (rows : Rows) (tables : OrderTables) (prior : Prior)
    (mode : String) (order : Direction) : MassPair :=
  ⟨modeOrderBand q rows prior tables mode order Prod.fst,
    modeOrderBand q rows prior tables mode order Prod.snd⟩

noncomputable def orderMass (f : Family q lookup rows) (prior : Prior) (mode : String) (order : Direction) : ℝ :=
  mass f prior (· == mode) (orderSections f order)

noncomputable def outsideMass (f : Family q lookup rows) (prior : Prior) (mode : String) (order : Direction) : ℝ :=
  mass f prior (· == mode) (fun i => (orderSections f order i)ᶜ)

structure OrderClaim (f : Family q lookup rows) (prior : Prior) (mode : String) (order : Direction)
    (result : Projection) : Prop where
  mass_checks : result.Sound (orderMass f prior mode order) (outsideMass f prior mode order)
  shared_normalizer : selectedMass f prior mode = orderMass f prior mode order + outsideMass f prior mode order
  conditional_order : ∀ band, result.status = .conditional band →
    IsProbabilityMeasure (law f prior) ∧ 0 < (law f prior).real (selectedSet n rows mode) ∧
      Contains band ((law f prior).real (jointOrder f mode order) / (law f prior).real (selectedSet n rows mode))
  zero_mode : result.status = .zeroEvidence → selectedMass f prior mode = 0

theorem original_posterior_order
    (dimension : n = 1 ∨ n = 2) (original : rowsOK q lookup rows = true)
    (nonnegative : lowerChecks rows = true) {tables : OrderTables}
    (orders : orderChecks q lookup rows tables = true)
    (f : Family q lookup rows) (scenario : String) (prior : Prior) (adopted : (scenario, prior) ∈ q.priors)
    (mode : String) (order : Direction) (approximation : Approximation)
    (eventWarrant : approximation.event.Warranted (orderMass f prior mode order))
    (otherWarrant : approximation.other.Warranted (outsideMass f prior mode order)) :
    ∃ result, replay (originalBands q rows tables prior mode order) approximation = some result ∧
      OrderClaim f prior mode order result := by
  have originalBounds : (originalBands q rows tables prior mode order).Bounds
      (orderMass f prior mode order) (outsideMass f prior mode order) :=
    mode_order_bounds dimension original orders f scenario prior adopted mode order
  obtain ⟨result, exactResult, numeric⟩ := replay_sound originalBounds eventWarrant otherWarrant
  have measured := orderSections_measurable f order
  have partition : selectedMass f prior mode = orderMass f prior mode order + outsideMass f prior mode order :=
    selected_partition_by q lookup dimension rows original f prior mode (orderSections f order) measured
  have fitted := CoupledChronologyComponentPosterior.mass_report q lookup dimension rows original nonnegative
    f scenario prior adopted mode
  have physical := labelled_posterior q lookup dimension rows original f scenario prior adopted mode
  refine ⟨result, exactResult, ⟨numeric, partition, ?_, ?_⟩⟩
  · intro band issued
    have guarded := numeric.2
    rw [issued] at guarded
    obtain ⟨denominator, enclosed⟩ := guarded
    have selectedPositive : 0 < selectedMass f prior mode := partition.symm ▸ denominator
    have other := fitted.scenarioBounds.other
    have otherNonnegative : 0 ≤ otherMass f prior mode :=
      (show (0 : ℝ) ≤ _ by exact_mod_cast other.nonnegative).trans other.lower
    have fullPositive : 0 < fullMass f prior := by
      rw [fitted.scenarioBounds.whole]
      exact add_pos_of_pos_of_nonneg selectedPositive otherNonnegative
    have stable : (law f prior).real (jointOrder f mode order) / (law f prior).real (selectedSet n rows mode) =
        orderMass f prior mode order / selectedMass f prior mode := by
      have sectionMass := physical.sections (orderSections f order) measured fullPositive
      rw [show (law f prior).real (jointOrder f mode order) = orderMass f prior mode order / fullMass f prior from sectionMass,
        physical.selected fullPositive]
      field_simp [ne_of_gt fullPositive, ne_of_gt selectedPositive]
    exact ⟨physical.probability fullPositive, (physical.selected fullPositive).symm ▸
      div_pos selectedPositive fullPositive, by rw [stable, partition]; exact enclosed⟩
  · intro zeroResult
    have zero := numeric.2
    rw [zeroResult] at zero
    exact partition.trans zero

#print axioms original_posterior_order

end GeoLean.UQ.CoupledModeApproximationBridge
