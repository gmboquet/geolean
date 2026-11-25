import GeoLean.Validation.DatedControlProjection

namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (Band realBand)

private def MaterialMode.withoutSystematic {basis : CalibrationBasis} (mode : MaterialMode basis) : Calibration :=
  { mode.calibration with terms := { mode.calibration.terms with systematic := (0, 0) } }

/-- Normalized apparent age with the independent laboratory and reservoir
  corrections removed, leaving the material age plus the systematic term. -/
def MaterialMode.materialWithSystematicBand {basis : CalibrationBasis} (mode : MaterialMode basis) : Band :=
  mode.withoutSystematic.materialBand

theorem MaterialMode.materialWithSystematic_sound {basis : CalibrationBasis} (mode : MaterialMode basis)
    {coordinate material laboratory reservoir systematic : ℝ}
    (within : coordinate ∈ mode.reading.calibrated.realSupport)
    (labBound : laboratory ∈ realBand mode.registered.laboratory.band)
    (reservoirBound : reservoir ∈ realBand mode.registered.reservoir.band)
    (physical : apparentAge basis.timeAxis coordinate = material + laboratory + reservoir + systematic) :
    material + systematic ∈ realBand mode.materialWithSystematicBand := by
  apply mode.withoutSystematic.material_sound (systematic := 0) mode.ordered_interval within labBound reservoirBound
  · norm_num [MaterialMode.withoutSystematic, realBand]
  · change apparentAge basis.timeAxis coordinate = (material + systematic) + laboratory + reservoir + 0
    linarith only [physical]

def MaterialMode.materialGapBand {firstBasis secondBasis : CalibrationBasis}
    (first : MaterialMode firstBasis) (second : MaterialMode secondBasis) : Band :=
  (first.materialWithSystematicBand.1 - second.materialWithSystematicBand.2,
   first.materialWithSystematicBand.2 - second.materialWithSystematicBand.1)

/-- An actually shared signed systematic term cancels in the difference.
  Each mode retains its own original calibrated, laboratory and reservoir bounds. -/
theorem MaterialMode.materialGap_sound {firstBasis secondBasis : CalibrationBasis}
    (first : MaterialMode firstBasis) (second : MaterialMode secondBasis) {firstMaterial secondMaterial systematic : ℝ}
    (firstBound : firstMaterial + systematic ∈ realBand first.materialWithSystematicBand)
    (secondBound : secondMaterial + systematic ∈ realBand second.materialWithSystematicBand) :
    firstMaterial - secondMaterial ∈ realBand (first.materialGapBand second) := by
  simp only [realBand, MaterialMode.materialGapBand, Rat.cast_sub, Set.mem_Icc]
  exact ⟨by linarith only [firstBound.1, secondBound.2], by linarith only [firstBound.2, secondBound.1]⟩

#print axioms MaterialMode.materialWithSystematic_sound
#print axioms MaterialMode.materialGap_sound

end GeoLean.Validation.DatedControls
