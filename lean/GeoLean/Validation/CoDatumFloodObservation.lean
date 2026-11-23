import GeoLean.Validation.SharedSystematicConsistency

/-! Physical observation interpretation for a co-datum hydraulic patch.
The signed water-minus-bed contrast cancels a warranted common datum
offset. A separate bound on the contrast error supports depth arithmetic. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open SharedSystematicConsistency (Band realBand)

structure Pair (α : Type) where
  water : α
  bed : α
  deriving DecidableEq

def Pair.contrast {α : Type} [Sub α] (values : Pair α) : α :=
  values.water - values.bed

def physicalDepth (elevation : Pair ℝ) : ℝ :=
  max 0 elevation.contrast

structure CoDatum (observed truth residual : Pair ℝ) (datumOffset : ℝ) : Prop where
  water : observed.water = truth.water + datumOffset + residual.water
  bed : observed.bed = truth.bed + datumOffset + residual.bed

theorem CoDatum.contrast_eq {observed truth residual : Pair ℝ} {offset : ℝ}
    (joint : CoDatum observed truth residual offset) :
    truth.contrast = observed.contrast - residual.contrast := by
  simp only [Pair.contrast, joint.water, joint.bed]
  linarith

structure Enclosure where
  readings : Pair Band
  contrastResidual : Band
  deriving DecidableEq

def Enclosure.elevationContrast (original : Enclosure) : Band :=
  (original.readings.water.1 - original.readings.bed.2 - original.contrastResidual.2,
    original.readings.water.2 - original.readings.bed.1 - original.contrastResidual.1)

def Enclosure.depth (original : Enclosure) : Band :=
  (max 0 original.elevationContrast.1, max 0 original.elevationContrast.2)

theorem Enclosure.contrast_sound (original : Enclosure)
    {observed truth residual : Pair ℝ} {offset : ℝ} (joint : CoDatum observed truth residual offset)
    (water : observed.water ∈ realBand original.readings.water)
    (bed : observed.bed ∈ realBand original.readings.bed)
    (contrast : residual.contrast ∈ realBand original.contrastResidual) :
    truth.contrast ∈ realBand original.elevationContrast := by
  rw [joint.contrast_eq]
  simp only [realBand, Enclosure.elevationContrast, Rat.cast_sub, Set.mem_Icc, Pair.contrast] at water bed ⊢
  exact ⟨sub_le_sub (sub_le_sub water.1 bed.2) contrast.2,
    sub_le_sub (sub_le_sub water.2 bed.1) contrast.1⟩

theorem Enclosure.depth_sound (original : Enclosure)
    {observed truth residual : Pair ℝ} {offset : ℝ} (joint : CoDatum observed truth residual offset)
    (water : observed.water ∈ realBand original.readings.water)
    (bed : observed.bed ∈ realBand original.readings.bed)
    (contrast : residual.contrast ∈ realBand original.contrastResidual) :
    physicalDepth truth ∈ realBand original.depth := by
  have bounds := original.contrast_sound joint water bed contrast
  simpa only [realBand, Enclosure.depth, Rat.cast_max, Rat.cast_zero, physicalDepth, Set.mem_Icc] using
    (show max 0 (original.elevationContrast.1 : ℝ) ≤ max 0 truth.contrast ∧
        max 0 truth.contrast ≤ max 0 (original.elevationContrast.2 : ℝ) from
      ⟨max_le_max le_rfl bounds.1, max_le_max le_rfl bounds.2⟩)

#print axioms CoDatum.contrast_eq
#print axioms Enclosure.contrast_sound
#print axioms Enclosure.depth_sound

end GeoLean.Validation.CoDatumFloodObservation
