import GeoLean.UQ.PilotUncertaintyRoster
import GeoLean.UQ.CoupledModeApproximationSource

/-! Project pilot inverse precision from an exact retained mode-order
receipt. Zero posterior mass and an unresolved normalizer keep their
separate original meanings even when both leave precision open. -/
namespace GeoLean.UQ.PilotInversePrecision

open GeoLean.General (SourceIndex)
open PilotUncertaintyUtility
open PilotUncertaintyRoster (Row)
open CoupledModeApproximation (Status)
open CoupledModeApproximationBatch (Entry Key)
open CoupledModeApproximationBridge (OrderClaim)
open CoupledChronologyPosteriorLaw (Family)
open CoupledChronologyComponentMeasure (law jointOrder selectedSet)
open CalibratedPosteriorBounds (Contains)
open MeasureTheory

structure Selection where
  candidate : SourceIndex
  request : SourceIndex
  report : SourceIndex
  warrant : SourceIndex
  deriving DecidableEq

def Selection.Binds (selected : Selection) (pins : CoupledModeApproximationSource.Pins)
    (entry : Entry) : Prop :=
  selected.candidate = pins.candidate ∧ selected.request = pins.request ∧
    selected.report = pins.report ∧ selected.warrant = entry.warrant

instance (selected : Selection) (pins : CoupledModeApproximationSource.Pins) (entry : Entry) :
    Decidable (selected.Binds pins entry) := by
  unfold Selection.Binds
  infer_instance

def expectedKey (scope : Scope) : Key := ⟨scope.prior, scope.mode, scope.inverseOrder⟩

def probabilityBand : Status → Option ForwardSource.Interval
  | .conditional band => some ⟨band.1, band.2⟩
  | .zeroEvidence | .normalizerUnresolved => none

variable {n : ℕ} {originals pins limits bits lookup rows tables}
  {source : CoupledModeApproximationSource.Certificate (n := n) originals pins limits bits lookup rows tables}

structure Certificate (row : Row) (selected : Selection)
    (source : CoupledModeApproximationSource.Certificate (n := n) originals pins limits bits lookup rows tables) where
  entry : Entry
  selected_originals : selected.Binds pins entry
  retained : entry ∈ source.entries
  exact_target : pins.target = row.criterion.scope.inverseTarget
  exact_key : entry.key = expectedKey row.criterion.scope
  exact_projection : row.observed.inverse = probabilityBand entry.projection.status

inductive Failure
  | originalMismatch
  | unretainedEntry
  | targetMismatch
  | orderScopeMismatch
  | precisionBandMismatch
  deriving DecidableEq, Repr

def check (row : Row) (selected : Selection) (entry : Entry)
    (source : CoupledModeApproximationSource.Certificate (n := n) originals pins limits bits lookup rows tables) :
    Except Failure (Certificate row selected source) := do
  if originalsExact : selected.Binds pins entry then
    if enrolled : entry ∈ source.entries then
      if target : pins.target = row.criterion.scope.inverseTarget then
        if key : entry.key = expectedKey row.criterion.scope then
          if value : row.observed.inverse = probabilityBand entry.projection.status then
            pure ⟨entry, originalsExact, enrolled, target, key, value⟩
          else throw .precisionBandMismatch
        else throw .orderScopeMismatch
      else throw .targetMismatch
    else throw .unretainedEntry
  else throw .originalMismatch

theorem Certificate.original_order_claim {row : Row} {selected : Selection}
    (checked : Certificate row selected source) (family : Family source.registration lookup rows)
    (warranted : ∀ prior, source.registration.priors.lookup checked.entry.key.prior = some prior →
      checked.entry.Warranted family prior) :
    ∃ prior, source.registration.priors.lookup row.criterion.scope.prior = some prior ∧
      OrderClaim family prior row.criterion.scope.mode row.criterion.scope.inverseOrder
        checked.entry.projection := by
  simpa only [checked.exact_key, expectedKey] using
    source.conditional_order family checked.entry checked.retained warranted

theorem Certificate.conditional_precision {row : Row} {selected : Selection}
    (checked : Certificate row selected source) (family : Family source.registration lookup rows)
    (warranted : ∀ prior, source.registration.priors.lookup checked.entry.key.prior = some prior →
      checked.entry.Warranted family prior)
    (passes : row.decisions.inversePrecision = .met) :
    ∃ prior band, source.registration.priors.lookup row.criterion.scope.prior = some prior ∧
      row.observed.inverse = some ⟨band.1, band.2⟩ ∧ band.2 - band.1 ≤ row.criterion.maximumInverseWidth ∧
      IsProbabilityMeasure (law family prior) ∧
      0 < (law family prior).real (selectedSet n rows row.criterion.scope.mode) ∧
      Contains band ((law family prior).real (jointOrder family row.criterion.scope.mode row.criterion.scope.inverseOrder) /
        (law family prior).real (selectedSet n rows row.criterion.scope.mode)) := by
  obtain ⟨observed, exactObserved, precision⟩ := (evaluate_inverse_met_iff row.criterion row.observed).mp passes
  obtain ⟨prior, priorExact, claim⟩ := checked.original_order_claim family warranted
  rw [checked.exact_projection] at exactObserved
  cases issued : checked.entry.projection.status with
  | zeroEvidence => simp [issued, probabilityBand] at exactObserved
  | normalizerUnresolved => simp [issued, probabilityBand] at exactObserved
  | conditional band =>
    have bandExact : observed = ⟨band.1, band.2⟩ := by
      simpa [issued, probabilityBand] using exactObserved.symm
    exact ⟨prior, band, priorExact, by simp [checked.exact_projection, issued, probabilityBand],
      by simpa [bandExact, width] using precision, claim.conditional_order band issued⟩

#print axioms Certificate.original_order_claim
#print axioms Certificate.conditional_precision

end GeoLean.UQ.PilotInversePrecision
