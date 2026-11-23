import GeoLean.Validation.DatedControlHorizonSource
import GeoLean.Validation.DatedControlMechanismProjection

/-! The registered archive keeps one affine calibration parameter at each
enrolled horizon. Intersect that parameter's original support with each
dated deposition alternative. -/
namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (Band realBand)

private def restrictUpper (support coefficients : Band) (ceiling : ℚ) : Band :=
  let boundary := (ceiling - coefficients.1) / coefficients.2
  if 0 < coefficients.2 then (support.1, min support.2 boundary)
  else if coefficients.2 < 0 then (max support.1 boundary, support.2)
  else if coefficients.1 ≤ ceiling then support else (1, 0)

private theorem mem_restrictUpper (support coefficients : Band) (ceiling : ℚ) (parameter : ℝ) :
    parameter ∈ realBand (restrictUpper support coefficients ceiling) ↔
      parameter ∈ realBand support ∧ atCalibrationReal coefficients parameter ≤ (ceiling : ℝ) := by
  by_cases rising : 0 < coefficients.2
  · have sign : (0 : ℝ) < coefficients.2 := by exact_mod_cast rising
    simp only [restrictUpper, if_pos rising, realBand, Set.mem_Icc, Rat.cast_min, Rat.cast_div,
      Rat.cast_sub, le_min_iff, le_div_iff₀ sign, atCalibrationReal]
    constructor
    · rintro ⟨low, high, bound⟩
      exact ⟨⟨low, high⟩, by linarith⟩
    · rintro ⟨⟨low, high⟩, bound⟩
      exact ⟨low, high, by linarith⟩
  · by_cases falling : coefficients.2 < 0
    · have sign : (coefficients.2 : ℝ) < 0 := by exact_mod_cast falling
      simp only [restrictUpper, if_neg rising, if_pos falling, realBand, Set.mem_Icc, Rat.cast_max,
        Rat.cast_div, Rat.cast_sub, max_le_iff, div_le_iff_of_neg sign, atCalibrationReal]
      constructor
      · rintro ⟨⟨low, bound⟩, high⟩
        exact ⟨⟨low, high⟩, by linarith⟩
      · rintro ⟨⟨low, high⟩, bound⟩
        exact ⟨⟨low, by linarith⟩, high⟩
    · have flat : coefficients.2 = 0 :=
        le_antisymm (le_of_not_gt rising) (le_of_not_gt falling)
      by_cases admitted : coefficients.1 ≤ ceiling
      · have within : (coefficients.1 : ℝ) ≤ ceiling := by exact_mod_cast admitted
        simp [restrictUpper, flat, atCalibrationReal, admitted, within]
      · have outside : ¬ (coefficients.1 : ℝ) ≤ ceiling := by exact_mod_cast admitted
        simp only [restrictUpper, flat, atCalibrationReal, Rat.cast_zero, zero_mul, add_zero,
          lt_irrefl, if_false, if_neg admitted, outside, and_false, iff_false]
        intro inside
        have low : (1 : ℝ) ≤ parameter := by simpa [realBand] using inside.1
        have high : parameter ≤ (0 : ℝ) := by simpa [realBand] using inside.2
        linarith

def AgeConstraint.parameterSupport (constraint : AgeConstraint) (coefficients support : Band) : Band :=
  match constraint with
  | .bounded band =>
    restrictUpper (restrictUpper support coefficients band.2) (-coefficients.1, -coefficients.2) (-band.1)
  | .atMost older => restrictUpper support coefficients older
  | .unresolved => support

theorem AgeConstraint.parameterSupport_exact (constraint : AgeConstraint) (coefficients support : Band)
    (parameter : ℝ) :
    parameter ∈ realBand (constraint.parameterSupport coefficients support) ↔
      parameter ∈ realBand support ∧ constraint.Contains (atCalibrationReal coefficients parameter) := by
  cases constraint with
  | unresolved => simp [AgeConstraint.parameterSupport, AgeConstraint.Contains]
  | atMost older => exact mem_restrictUpper support coefficients older parameter
  | bounded band =>
    change parameter ∈ realBand (restrictUpper (restrictUpper support coefficients band.2)
      (-coefficients.1, -coefficients.2) (-band.1)) ↔ _
    rw [mem_restrictUpper, mem_restrictUpper]
    have lower :
        atCalibrationReal (-coefficients.1, -coefficients.2) parameter ≤ (-band.1 : ℚ) ↔
          (band.1 : ℝ) ≤ atCalibrationReal coefficients parameter := by
      simp only [atCalibrationReal, Rat.cast_neg, neg_mul]
      constructor <;> intro h <;> linarith
    rw [lower]
    simp only [AgeConstraint.Contains, realBand, Set.mem_Icc]
    tauto

inductive HorizonDecision where
  | possible (support : Band)
  | adverse
  | unresolved
  deriving DecidableEq, Repr

def AgeConstraint.compareHorizon (constraint : AgeConstraint) (coefficients support : Band) : HorizonDecision :=
  if constraint = .unresolved then .unresolved
  else
    let compatible := constraint.parameterSupport coefficients support
    if compatible.1 ≤ compatible.2 then .possible compatible else .adverse

theorem AgeConstraint.compareHorizon_exact (constraint : AgeConstraint) (coefficients support : Band)
    (parameter : ℝ) (resolved : constraint ≠ .unresolved) :
    (match constraint.compareHorizon coefficients support with
     | .possible compatible => parameter ∈ realBand compatible
     | .adverse | .unresolved => False) ↔
       parameter ∈ realBand support ∧ constraint.Contains (atCalibrationReal coefficients parameter) := by
  rw [← constraint.parameterSupport_exact coefficients support]
  simp only [AgeConstraint.compareHorizon, if_neg resolved]
  by_cases nonempty :
      (constraint.parameterSupport coefficients support).1 ≤ (constraint.parameterSupport coefficients support).2
  · rw [if_pos nonempty]
  · rw [if_neg nonempty]
    exact ⟨False.elim, fun inside => nonempty (by exact_mod_cast inside.1.trans inside.2)⟩

def DateReadout.compareHorizon
    {selected control basis limits reference raw mechanismBytes evidence mechanismLimits archive locationBytes}
    (readout : DateReadout selected control basis limits reference raw)
    (mechanism : CheckedMechanism selected.scope control selected.adoptedAt mechanismBytes evidence mechanismLimits)
    (horizon : CheckedHorizon selected.scope control.location archive locationBytes) :
    Option (List (DepositionMode basis mechanism.decoded.val.basis × HorizonDecision)) :=
  (readout.depositionModes mechanism).map (List.map fun mode =>
    (mode, mode.constraint.compareHorizon horizon.projected.coefficients horizon.projected.parameterSupport))

#print axioms AgeConstraint.parameterSupport_exact
#print axioms AgeConstraint.compareHorizon_exact

end GeoLean.Validation.DatedControls
