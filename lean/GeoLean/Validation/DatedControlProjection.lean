import GeoLean.Validation.DatedControlReading

/-! Project each verified date alternative with its own registered curve
and signed corrections. Each output preserves the original reading and
the correction sources for later mechanism and joint-history checks. -/
namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (Band realBand)

structure MaterialMode (basis : CalibrationBasis) where
  reading : ModeReading
  registered : CalibrationMode
  registered_member : registered ∈ basis.modes
  exact_identity : registered.identity = reading.identity
  ordered_interval : reading.calibrated.lower ≤ reading.calibrated.upper
  valid_corrections : registered.terms.Valid

def MaterialMode.calibration {basis : CalibrationBasis} (mode : MaterialMode basis) : Calibration :=
  ⟨basis.timeAxis, mode.reading.calibrated, mode.registered.terms⟩

def MaterialMode.materialBand {basis : CalibrationBasis} (mode : MaterialMode basis) : Band :=
  mode.calibration.materialBand

theorem MaterialMode.material_ordered {basis : CalibrationBasis} (mode : MaterialMode basis) :
    mode.materialBand.1 ≤ mode.materialBand.2 := by
  have apparent : (ageBand basis.timeAxis mode.reading.calibrated).1 ≤
      (ageBand basis.timeAxis mode.reading.calibrated).2 := sub_le_sub_left min_le_max _
  have valid := mode.valid_corrections
  exact sub_le_sub (sub_le_sub (sub_le_sub apparent valid.1) valid.2.2.1) valid.2.2.2

theorem MaterialMode.material_sound {basis : CalibrationBasis} (mode : MaterialMode basis)
    {coordinate material laboratory reservoir systematic : ℝ}
    (within : coordinate ∈ mode.reading.calibrated.realSupport)
    (labBound : laboratory ∈ realBand mode.registered.laboratory.band)
    (reservoirBound : reservoir ∈ realBand mode.registered.reservoir.band)
    (systematicBound : systematic ∈ realBand mode.registered.systematic.band)
    (physical : apparentAge basis.timeAxis coordinate = material + laboratory + reservoir + systematic) :
    material ∈ realBand mode.materialBand :=
  mode.calibration.material_sound mode.ordered_interval within labBound reservoirBound systematicBound physical

/-- At a fixed material age, every admitted systematic correction has a
coordinate and separately supported laboratory and reservoir witnesses. -/
theorem MaterialMode.biasRange_iff {basis : CalibrationBasis} (mode : MaterialMode basis)
    (material : ℚ) (bias : ℝ) :
    bias ∈ realBand (mode.calibration.biasRange material) ↔
      bias ∈ realBand mode.registered.systematic.band ∧
        ∃ coordinate ∈ mode.reading.calibrated.realSupport,
          ∃ laboratory ∈ realBand mode.registered.laboratory.band,
            ∃ reservoir ∈ realBand mode.registered.reservoir.band,
              apparentAge basis.timeAxis coordinate = (material : ℝ) + laboratory + reservoir + bias :=
  mode.calibration.biasRange_iff material bias mode.ordered_interval mode.valid_corrections

def VerifiedDate.projectMode {selected control basis reference raw limits}
    (checked : VerifiedDate selected control basis reference raw limits) (reading : ModeReading)
    (enrolled : reading ∈ checked.decoded.val.modes) : MaterialMode basis :=
  match found : basis.modes.find? (fun mode => decide (mode.identity = reading.identity)) with
  | none => False.elim (by
      obtain ⟨registered, present, same⟩ := checked.registered_mode enrolled
      exact (List.find?_eq_none.mp found registered present) (decide_eq_true same))
  | some mode =>
    have present := List.mem_of_find?_eq_some found
    have same := List.find?_some (p := fun (row : CalibrationMode) => decide (row.identity = reading.identity)) found
    ⟨reading, mode, present, of_decide_eq_true same, checked.ordered_intervals reading enrolled,
      checked.valid_basis_modes.2.2 mode present⟩

theorem VerifiedDate.projectMode_reading {selected control basis reference raw limits}
    (checked : VerifiedDate selected control basis reference raw limits) (reading : ModeReading)
    (enrolled : reading ∈ checked.decoded.val.modes) :
    (checked.projectMode reading enrolled).reading = reading := by
  unfold VerifiedDate.projectMode
  split
  · contradiction
  · rfl

def VerifiedDate.materialModes {selected control basis reference raw limits}
    (checked : VerifiedDate selected control basis reference raw limits) : List (MaterialMode basis) :=
  checked.decoded.val.modes.attach.map (fun mode => checked.projectMode mode.val mode.property)

theorem VerifiedDate.materialModes_readings {selected control basis reference raw limits}
    (checked : VerifiedDate selected control basis reference raw limits) :
    checked.materialModes.map MaterialMode.reading = checked.decoded.val.modes := by
  rw [VerifiedDate.materialModes, List.map_map]
  change (checked.decoded.val.modes.attach.map fun mode =>
    (checked.projectMode mode.val mode.property).reading) = checked.decoded.val.modes
  simp only [VerifiedDate.projectMode_reading]
  exact List.attach_map_subtype_val checked.decoded.val.modes

def DateReadout.materialModes {selected control basis limits reference raw} :
    DateReadout selected control basis limits reference raw → Option (List (MaterialMode basis))
  | .missing => none
  | .original checked => some checked.materialModes

#print axioms MaterialMode.material_ordered
#print axioms MaterialMode.material_sound
#print axioms MaterialMode.biasRange_iff
#print axioms VerifiedDate.materialModes_readings

end GeoLean.Validation.DatedControls
