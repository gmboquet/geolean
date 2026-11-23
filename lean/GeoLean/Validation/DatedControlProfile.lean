import GeoLean.Statistics.ChronologyOriginals
import GeoLean.Validation.DatedControlMixing

/-! Original sampled ages and hiatus differences retain the same
calibration coordinate on the registered section. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.Statistics.ChronologyOriginals (RegisteredSample)
open GeoLean.Statistics.ChronologyAffineCells (affine_order_on_interval)
open SharedSystematicConsistency (Band realBand)

def atCalibration (coefficients : ℚ × ℚ) (parameter : ℚ) : ℚ :=
  coefficients.1 + coefficients.2 * parameter

noncomputable def atCalibrationReal (coefficients : ℚ × ℚ) (parameter : ℝ) : ℝ :=
  (coefficients.1 : ℝ) + (coefficients.2 : ℝ) * parameter

def affineBand (coefficients : ℚ × ℚ) (support : Band) : Band :=
  let first := atCalibration coefficients support.1
  let last := atCalibration coefficients support.2
  (min first last, max first last)

theorem affineBand_sound (coefficients : ℚ × ℚ) {support : Band} {parameter : ℝ}
    (within : parameter ∈ realBand support) :
    atCalibrationReal coefficients parameter ∈ realBand (affineBand coefficients support) := by
  let low := (affineBand coefficients support).1
  let high := (affineBand coefficients support).2
  have minFirst : (low : ℝ) ≤ atCalibrationReal coefficients support.1 := by
    simpa only [atCalibrationReal, atCalibration, Rat.cast_add, Rat.cast_mul] using
      (show (low : ℝ) ≤ (atCalibration coefficients support.1 : ℝ) from
        by exact_mod_cast min_le_left (atCalibration coefficients support.1) (atCalibration coefficients support.2))
  have minLast : (low : ℝ) ≤ atCalibrationReal coefficients support.2 := by
    simpa only [atCalibrationReal, atCalibration, Rat.cast_add, Rat.cast_mul] using
      (show (low : ℝ) ≤ (atCalibration coefficients support.2 : ℝ) from
        by exact_mod_cast min_le_right (atCalibration coefficients support.1) (atCalibration coefficients support.2))
  have maxFirst : atCalibrationReal coefficients support.1 ≤ (high : ℝ) := by
    simpa only [atCalibrationReal, atCalibration, Rat.cast_add, Rat.cast_mul] using
      (show (atCalibration coefficients support.1 : ℝ) ≤ (high : ℝ) from
        by exact_mod_cast le_max_left (atCalibration coefficients support.1) (atCalibration coefficients support.2))
  have maxLast : atCalibrationReal coefficients support.2 ≤ (high : ℝ) := by
    simpa only [atCalibrationReal, atCalibration, Rat.cast_add, Rat.cast_mul] using
      (show (atCalibration coefficients support.2 : ℝ) ≤ (high : ℝ) from
        by exact_mod_cast le_max_right (atCalibration coefficients support.1) (atCalibration coefficients support.2))
  constructor
  · simpa only [zero_mul, add_zero, atCalibrationReal] using
      (affine_order_on_interval (firstBase := (low : ℝ)) (firstSlope := 0)
        (secondBase := (coefficients.1 : ℝ)) (secondSlope := (coefficients.2 : ℝ))
        (by simpa [atCalibrationReal] using minFirst) (by simpa [atCalibrationReal] using minLast) within)
  · simpa only [zero_mul, add_zero, atCalibrationReal] using
      (affine_order_on_interval (firstBase := (coefficients.1 : ℝ)) (firstSlope := (coefficients.2 : ℝ))
        (secondBase := (high : ℝ)) (secondSlope := 0)
        (by simpa [atCalibrationReal] using maxFirst) (by simpa [atCalibrationReal] using maxLast) within)

structure Contact where
  shallower : RegisteredSample
  deeper : RegisteredSample

def Contact.Matches (contact : Contact) : Prop :=
  contact.shallower.location.section = contact.deeper.location.section ∧
    contact.shallower.location.depth = contact.deeper.location.depth ∧
    contact.shallower.location.side = "shallower" ∧ contact.deeper.location.side = "deeper" ∧
    contact.shallower.segmentDepth.2 = contact.shallower.location.depth ∧
    contact.deeper.segmentDepth.1 = contact.deeper.location.depth ∧
    contact.shallower.calibrationParameter = contact.deeper.calibrationParameter ∧
    contact.shallower.parameterSupport = contact.deeper.parameterSupport

instance (contact : Contact) : Decidable contact.Matches := by
  unfold Contact.Matches
  infer_instance

def Contact.gapCoefficients (contact : Contact) : ℚ × ℚ :=
  (contact.deeper.coefficients.1 - contact.shallower.coefficients.1,
    contact.deeper.coefficients.2 - contact.shallower.coefficients.2)

def Contact.gap (contact : Contact) : Band :=
  affineBand contact.gapCoefficients contact.shallower.parameterSupport

theorem Contact.gap_sound (contact : Contact) {parameter : ℝ}
    (supported : parameter ∈ realBand contact.shallower.parameterSupport) :
    atCalibrationReal contact.deeper.coefficients parameter -
      atCalibrationReal contact.shallower.coefficients parameter ∈ realBand contact.gap := by
  have identity : atCalibrationReal contact.gapCoefficients parameter =
      atCalibrationReal contact.deeper.coefficients parameter -
        atCalibrationReal contact.shallower.coefficients parameter := by
    simp only [atCalibrationReal, Contact.gapCoefficients, Rat.cast_sub]
    ring
  simpa only [Contact.gap, ← identity] using affineBand_sound contact.gapCoefficients supported

theorem Contact.positive_hiatus (contact : Contact) {parameter : ℝ}
    (supported : parameter ∈ realBand contact.shallower.parameterSupport)
    (positive : 0 < contact.gap.1) :
    atCalibrationReal contact.shallower.coefficients parameter <
      atCalibrationReal contact.deeper.coefficients parameter := by
  have gapBound := (contact.gap_sound supported).1
  have greater : (0 : ℝ) < contact.gap.1 := by exact_mod_cast positive
  linarith

#print axioms affineBand_sound
#print axioms Contact.gap_sound
#print axioms Contact.positive_hiatus

end GeoLean.Validation.DatedControls
