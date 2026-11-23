import GeoLean.Validation.DatedControlProjection

/-! An original calibrated date bounds the material age. In a registered
one-sided reworking mechanism, this implies a finite lead at any proposed
deposition age without adding a physical premise. -/
namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (Band realBand)

def MaterialMode.impliedLead {basis : CalibrationBasis} (mode : MaterialMode basis)
    (deposition : ℚ) : Band :=
  (0, mode.materialBand.2 - deposition)

theorem MaterialMode.impliedLead_exact {basis : CalibrationBasis} (mode : MaterialMode basis)
    (deposition : ℚ) {coordinate material laboratory reservoir systematic : ℝ}
    (within : coordinate ∈ mode.reading.calibrated.realSupport)
    (labBound : laboratory ∈ realBand mode.registered.laboratory.band)
    (reservoirBound : reservoir ∈ realBand mode.registered.reservoir.band)
    (systematicBound : systematic ∈ realBand mode.registered.systematic.band)
    (reading : apparentAge basis.timeAxis coordinate = material + laboratory + reservoir + systematic) :
    (deposition : ℝ) ≤ material ↔ material - (deposition : ℝ) ∈ realBand (mode.impliedLead deposition) := by
  have age := (mode.material_sound within labBound reservoirBound systematicBound reading).2
  simp only [MaterialMode.impliedLead, realBand, Set.mem_Icc, Rat.cast_zero, Rat.cast_sub]
  exact ⟨fun before => ⟨sub_nonneg.mpr before, sub_le_sub_right age _⟩, fun lead => sub_nonneg.mp lead.1⟩

#print axioms MaterialMode.impliedLead_exact

end GeoLean.Validation.DatedControls
