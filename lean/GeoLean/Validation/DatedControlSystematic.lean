import GeoLean.Validation.DatedControlProfile
import GeoLean.Validation.SharedBiasIntersection

/-! Interpret a possible signed systematic correction at a selected
material-age witness. The other corrections retain their original
intervals and can vary within them independently of this common value. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General.TemporalTargetSource (Axis Interval)
open SharedSystematicConsistency (Band Reading realBand)
open SharedBiasIntersection (intersect mem_intersect)

theorem ageBand_complete (axis : Axis) (calibrated : Interval)
    (ordered : calibrated.lower ≤ calibrated.upper) {age : ℝ} (inside : age ∈ realBand (ageBand axis calibrated)) :
    ∃ coordinate ∈ calibrated.realSupport, apparentAge axis coordinate = age := by
  have bounds := inside
  simp only [realBand, ageBand, Set.mem_Icc, Rat.cast_sub, Rat.cast_max, Rat.cast_min,
    Rat.cast_ofNat, ← Axis.toCanonicalReal_rational] at bounds
  have inImage : 1950 - age ∈ axis.toCanonicalReal '' calibrated.realSupport := by
    rw [axis.image_realSupport calibrated ordered]
    exact ⟨by linarith [bounds.2], by linarith [bounds.1]⟩
  obtain ⟨coordinate, supported, same⟩ := inImage
  exact ⟨coordinate, supported, by simp [apparentAge, same]⟩

def sumBand (first second : Band) : Band :=
  (first.1 + second.1, first.2 + second.2)

theorem mem_sumBand (first second : Band) (firstOrdered : first.1 ≤ first.2)
    (secondOrdered : second.1 ≤ second.2) (error : ℝ) :
    error ∈ realBand (sumBand first second) ↔
      ∃ left ∈ realBand first, ∃ right ∈ realBand second, left + right = error := by
  have firstOrderedReal : (first.1 : ℝ) ≤ first.2 := by exact_mod_cast firstOrdered
  have secondOrderedReal : (second.1 : ℝ) ≤ second.2 := by exact_mod_cast secondOrdered
  simp only [realBand, sumBand, Set.mem_Icc, Rat.cast_add]
  constructor
  · intro allowed
    let left := max (first.1 : ℝ) (error - second.2)
    have leftLo : (first.1 : ℝ) ≤ left := le_max_left _ _
    have leftHi : left ≤ (first.2 : ℝ) := max_le firstOrderedReal (by linarith [allowed.2])
    have totalLo : left ≤ error - (second.1 : ℝ) :=
      max_le (by linarith [allowed.1]) (sub_le_sub_left secondOrderedReal _)
    have totalHi : error - (second.2 : ℝ) ≤ left := le_max_right _ _
    exact ⟨left, ⟨leftLo, leftHi⟩, error - left,
      ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨left, leftBounds, right, rightBounds, rfl⟩
    exact ⟨add_le_add leftBounds.1 rightBounds.1, add_le_add leftBounds.2 rightBounds.2⟩

def Calibration.biasReading (original : Calibration) (material : ℚ) : Reading :=
  ⟨material, ageBand original.timeAxis original.calibrated, sumBand original.terms.laboratory original.terms.reservoir⟩

theorem Calibration.biasReading_valid (original : Calibration) (material : ℚ)
    (valid : original.terms.Valid) : (original.biasReading material).Valid :=
  ⟨sub_le_sub_left (min_le_max) _, add_le_add valid.1 valid.2.2.1⟩

def Calibration.biasRange (original : Calibration) (material : ℚ) : Band :=
  intersect original.terms.systematic (original.biasReading material).permitted

theorem Calibration.biasRange_iff (original : Calibration) (material : ℚ) (bias : ℝ)
    (ordered : original.calibrated.lower ≤ original.calibrated.upper) (valid : original.terms.Valid) :
    bias ∈ realBand (original.biasRange material) ↔
      bias ∈ realBand original.terms.systematic ∧
        ∃ coordinate ∈ original.calibrated.realSupport,
          ∃ laboratory ∈ realBand original.terms.laboratory, ∃ reservoir ∈ realBand original.terms.reservoir,
            apparentAge original.timeAxis coordinate = (material : ℝ) + laboratory + reservoir + bias := by
  rw [Calibration.biasRange, mem_intersect, Reading.permitted_iff (original.biasReading_valid material valid)]
  constructor
  · rintro ⟨biasBound, error, within, recorded⟩
    obtain ⟨lab, labBound, res, reservoirBound, same⟩ :=
      (mem_sumBand original.terms.laboratory original.terms.reservoir valid.1 valid.2.2.1 error).mp within
    obtain ⟨coordinate, supported, exactAge⟩ := ageBand_complete original.timeAxis original.calibrated ordered recorded
    change apparentAge original.timeAxis coordinate = (material : ℝ) + bias + error at exactAge
    exact ⟨biasBound, coordinate, supported, lab, labBound, res, reservoirBound, by linarith [exactAge, same]⟩
  · rintro ⟨biasBound, coordinate, supported, lab, labBound, res, reservoirBound, exactAge⟩
    refine ⟨biasBound, lab + res,
      (mem_sumBand original.terms.laboratory original.terms.reservoir valid.1 valid.2.2.1 (lab + res)).mpr
        ⟨lab, labBound, res, reservoirBound, rfl⟩, ?_⟩
    change (material : ℝ) + bias + (lab + res) ∈ realBand (ageBand original.timeAxis original.calibrated)
    have normalized : (material : ℝ) + bias + (lab + res) = apparentAge original.timeAxis coordinate := by
      linarith
    rw [normalized]
    exact ageBand_sound original.timeAxis original.calibrated ordered supported

#print axioms mem_sumBand
#print axioms ageBand_complete
#print axioms Calibration.biasReading_valid
#print axioms Calibration.biasRange_iff

end GeoLean.Validation.DatedControls
