import GeoLean.General.TemporalTargetSource
import GeoLean.Validation.SharedSystematicConsistency

/-! A dated laboratory projection enters as an already calibrated
coordinate interval. Normalize it exactly and retain the independently
warranted laboratory, reservoir and shared systematic age corrections. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General.TemporalTargetSource (Axis Interval)
open SharedSystematicConsistency (Band realBand)

noncomputable def apparentAge (axis : Axis) (coordinate : ℝ) : ℝ :=
  1950 - axis.toCanonicalReal coordinate

def ageBand (axis : Axis) (calibrated : Interval) : Band :=
  (1950 - max (axis.toCanonical calibrated.lower) (axis.toCanonical calibrated.upper),
    1950 - min (axis.toCanonical calibrated.lower) (axis.toCanonical calibrated.upper))

theorem ageBand_sound (axis : Axis) (calibrated : Interval)
    (ordered : calibrated.lower ≤ calibrated.upper) {coordinate : ℝ}
    (within : coordinate ∈ calibrated.realSupport) :
    apparentAge axis coordinate ∈ realBand (ageBand axis calibrated) := by
  have image : axis.toCanonicalReal coordinate ∈ axis.toCanonicalReal '' calibrated.realSupport :=
    Set.mem_image_of_mem _ within
  rw [axis.image_realSupport calibrated ordered] at image
  simpa only [apparentAge, realBand, ageBand, Set.mem_Icc, Rat.cast_sub, Rat.cast_max, Rat.cast_min,
    Rat.cast_ofNat, Axis.toCanonicalReal_rational] using
    (show 1950 - max (axis.toCanonicalReal calibrated.lower) (axis.toCanonicalReal calibrated.upper)
          ≤ 1950 - axis.toCanonicalReal coordinate ∧
        1950 - axis.toCanonicalReal coordinate
          ≤ 1950 - min (axis.toCanonicalReal calibrated.lower) (axis.toCanonicalReal calibrated.upper) from
      ⟨sub_le_sub_left image.2 _, sub_le_sub_left image.1 _⟩)

structure Corrections where
  laboratory : Band
  reservoir : Band
  systematic : Band
  deriving DecidableEq

def Corrections.Valid (terms : Corrections) : Prop :=
  terms.laboratory.1 ≤ terms.laboratory.2 ∧
    0 ≤ terms.reservoir.1 ∧ terms.reservoir.1 ≤ terms.reservoir.2 ∧
      terms.systematic.1 ≤ terms.systematic.2

instance (terms : Corrections) : Decidable terms.Valid := by
  unfold Corrections.Valid
  infer_instance

def Corrections.corrected (terms : Corrections) (apparent : Band) : Band :=
  (apparent.1 - terms.laboratory.2 - terms.reservoir.2 - terms.systematic.2,
   apparent.2 - terms.laboratory.1 - terms.reservoir.1 - terms.systematic.1)

structure Calibration where
  timeAxis : Axis
  calibrated : Interval
  terms : Corrections
  deriving DecidableEq

def Calibration.materialBand (original : Calibration) : Band :=
  original.terms.corrected (ageBand original.timeAxis original.calibrated)

/-- The additive apparent-age chain uses years on the same canonical
older-positive axis. The systematic term may be shared with other dates. -/
theorem Calibration.material_sound (original : Calibration) {coordinate material laboratory reservoir systematic : ℝ}
    (ordered : original.calibrated.lower ≤ original.calibrated.upper)
    (within : coordinate ∈ original.calibrated.realSupport)
    (labBound : laboratory ∈ realBand original.terms.laboratory)
    (reservoirBound : reservoir ∈ realBand original.terms.reservoir)
    (systematicBound : systematic ∈ realBand original.terms.systematic)
    (physical : apparentAge original.timeAxis coordinate = material + laboratory + reservoir + systematic) :
    material ∈ realBand original.materialBand := by
  have apparent := ageBand_sound original.timeAxis original.calibrated ordered within
  simp only [realBand, Calibration.materialBand, Corrections.corrected, Rat.cast_sub, Set.mem_Icc]
  constructor
  · linarith [apparent.1, labBound.2, reservoirBound.2, systematicBound.2]
  · linarith [apparent.2, labBound.1, reservoirBound.1, systematicBound.1]

#print axioms ageBand_sound
#print axioms Calibration.material_sound

end GeoLean.Validation.DatedControls
