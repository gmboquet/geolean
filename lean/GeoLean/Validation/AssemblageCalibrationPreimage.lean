import GeoLean.Validation.AssemblageCalibrationRisk
import GeoLean.Validation.DatedControlHorizonComparison

/-! One calibration event constrains the same mixture fraction as every
other event. Restrict the current rational support by the exact affine
probability band from its two original endmembers. -/
namespace GeoLean.Validation.AssemblageObservation

open DatedControls (AgeConstraint atCalibrationReal)
open SharedSystematicConsistency (Band realBand)

def eventParameterSupport (support endmembers observed : Band) : Band :=
  (AgeConstraint.bounded observed).parameterSupport (endmembers.1, endmembers.2 - endmembers.1) support

theorem eventParameterSupport_exact (support endmembers observed : Band) (fraction : ℝ) :
    fraction ∈ realBand (eventParameterSupport support endmembers observed) ↔
      fraction ∈ realBand support ∧
        ((1 - fraction) * (endmembers.1 : ℝ) + fraction * (endmembers.2 : ℝ)) ∈ realBand observed := by
  have mixture :
      atCalibrationReal (endmembers.1, endmembers.2 - endmembers.1) fraction =
        (1 - fraction) * (endmembers.1 : ℝ) + fraction * (endmembers.2 : ℝ) := by
    simp only [atCalibrationReal, Rat.cast_sub]
    ring
  simpa only [eventParameterSupport, AgeConstraint.Contains, mixture] using
    (AgeConstraint.bounded observed).parameterSupport_exact (endmembers.1, endmembers.2 - endmembers.1)
      support fraction

theorem eventParameterSupport_feasible (support endmembers observed : Band) :
    (eventParameterSupport support endmembers observed).1 ≤ (eventParameterSupport support endmembers observed).2 ↔
      ∃ fraction ∈ realBand support,
        ((1 - fraction) * (endmembers.1 : ℝ) + fraction * (endmembers.2 : ℝ)) ∈ realBand observed := by
  constructor
  · intro ordered
    let fraction : ℝ := (eventParameterSupport support endmembers observed).1
    have selected : fraction ∈ realBand (eventParameterSupport support endmembers observed) := by
      refine ⟨le_rfl, ?_⟩
      dsimp [fraction]
      exact_mod_cast ordered
    obtain ⟨admitted, constrained⟩ := (eventParameterSupport_exact support endmembers observed fraction).mp selected
    exact ⟨fraction, admitted, constrained⟩
  · rintro ⟨fraction, admitted, constrained⟩
    have selected :=
      (eventParameterSupport_exact support endmembers observed fraction).mpr ⟨admitted, constrained⟩
    exact_mod_cast selected.1.trans selected.2

#print axioms eventParameterSupport_exact
#print axioms eventParameterSupport_feasible

end GeoLean.Validation.AssemblageObservation
