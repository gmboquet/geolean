import GeoLean.Validation.DatedControlReplay

/-! Both authorized display orientations describe the same chronology
when their exact canonical endpoints and signed corrections agree. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General.TemporalTargetSource (Axis Interval)

def SameCanonicalEndpoints (source : Axis) (first : Interval) (destination : Axis) (second : Interval) : Prop :=
  (source.toCanonical first.lower = destination.toCanonical second.lower ∧
    source.toCanonical first.upper = destination.toCanonical second.upper) ∨
  (source.toCanonical first.lower = destination.toCanonical second.upper ∧
    source.toCanonical first.upper = destination.toCanonical second.lower)

theorem ageBand_invariant {source destination first second}
    (same : SameCanonicalEndpoints source first destination second) :
    ageBand source first = ageBand destination second := by
  rcases same with ⟨lower, upper⟩ | ⟨reversedLower, reversedUpper⟩
  · simp only [ageBand, lower, upper]
  · simp only [ageBand, reversedLower, reversedUpper]
    rw [max_comm, min_comm]

theorem Calibration.materialBand_invariant {source destination : Calibration}
    (same : SameCanonicalEndpoints source.timeAxis source.calibrated destination.timeAxis destination.calibrated)
    (terms : source.terms = destination.terms) : source.materialBand = destination.materialBand := by
  simp only [Calibration.materialBand, ageBand_invariant same, terms]

theorem Calibration.biasRangeWithLead_invariant {source destination : Calibration}
    (same : SameCanonicalEndpoints source.timeAxis source.calibrated destination.timeAxis destination.calibrated)
    (terms : source.terms = destination.terms) (deposition : ℚ) (lead : SharedSystematicConsistency.Band) :
    source.biasRangeWithLead deposition lead = destination.biasRangeWithLead deposition lead := by
  simp only [Calibration.biasRangeWithLead, Calibration.biasReading, ageBand_invariant same, terms]

#print axioms ageBand_invariant
#print axioms Calibration.materialBand_invariant
#print axioms Calibration.biasRangeWithLead_invariant

end GeoLean.Validation.DatedControls
