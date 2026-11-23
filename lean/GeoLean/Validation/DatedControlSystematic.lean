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

private def residualBand (terms : Corrections) : Band :=
  (terms.laboratory.1 + terms.reservoir.1, terms.laboratory.2 + terms.reservoir.2)

private theorem residualBand_iff (terms : Corrections) (valid : terms.Valid) (error : ℝ) :
    error ∈ realBand (residualBand terms) ↔
      ∃ laboratory ∈ realBand terms.laboratory, ∃ reservoir ∈ realBand terms.reservoir,
        laboratory + reservoir = error := by
  have labOrdered : (terms.laboratory.1 : ℝ) ≤ terms.laboratory.2 := by exact_mod_cast valid.1
  have reservoirOrdered : (terms.reservoir.1 : ℝ) ≤ terms.reservoir.2 := by exact_mod_cast valid.2.2.1
  simp only [realBand, residualBand, Set.mem_Icc, Rat.cast_add]
  constructor
  · intro allowed
    let laboratory := max (terms.laboratory.1 : ℝ) (error - terms.reservoir.2)
    have labLo : (terms.laboratory.1 : ℝ) ≤ laboratory := le_max_left _ _
    have labHi : laboratory ≤ (terms.laboratory.2 : ℝ) := max_le labOrdered (by linarith [allowed.2])
    have totalLo : laboratory ≤ error - (terms.reservoir.1 : ℝ) :=
      max_le (by linarith [allowed.1]) (sub_le_sub_left reservoirOrdered _)
    have totalHi : error - (terms.reservoir.2 : ℝ) ≤ laboratory := le_max_right _ _
    exact ⟨laboratory, ⟨labLo, labHi⟩, error - laboratory,
      ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨laboratory, lab, reservoir, res, rfl⟩
    exact ⟨add_le_add lab.1 res.1, add_le_add lab.2 res.2⟩

def Calibration.biasReading (original : Calibration) (material : ℚ) : Reading :=
  ⟨material, ageBand original.timeAxis original.calibrated, residualBand original.terms⟩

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
    obtain ⟨lab, labBound, res, reservoirBound, same⟩ := (residualBand_iff original.terms valid error).mp within
    obtain ⟨coordinate, supported, exactAge⟩ := ageBand_complete original.timeAxis original.calibrated ordered recorded
    change apparentAge original.timeAxis coordinate = (material : ℝ) + bias + error at exactAge
    exact ⟨biasBound, coordinate, supported, lab, labBound, res, reservoirBound, by linarith [exactAge, same]⟩
  · rintro ⟨biasBound, coordinate, supported, lab, labBound, res, reservoirBound, exactAge⟩
    refine ⟨biasBound, lab + res,
      (residualBand_iff original.terms valid (lab + res)).mpr ⟨lab, labBound, res, reservoirBound, rfl⟩, ?_⟩
    change (material : ℝ) + bias + (lab + res) ∈ realBand (ageBand original.timeAxis original.calibrated)
    have normalized : (material : ℝ) + bias + (lab + res) = apparentAge original.timeAxis coordinate := by
      linarith
    rw [normalized]
    exact ageBand_sound original.timeAxis original.calibrated ordered supported

#print axioms ageBand_complete
#print axioms Calibration.biasReading_valid
#print axioms Calibration.biasRange_iff

end GeoLean.Validation.DatedControls
