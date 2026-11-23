import GeoLean.Validation.DatedControlHorizonComparison
import GeoLean.Validation.DatedControlSystematic
import GeoLean.Validation.DatedControlUnboundedLead

/-! At one proposed archive coordinate, bound the signed systematic
correction while preserving the calibrated reading, material age and
independent laboratory and reservoir errors. -/
namespace GeoLean.Validation.DatedControls

open SharedSystematicConsistency (Band Reading realBand)
open SharedBiasIntersection (intersect mem_intersect)

private def appendLead (reading : Reading) (lead : Band) : Reading :=
  { reading with residual := sumBand reading.residual lead }

private theorem appendLead_valid {reading : Reading} {lead : Band}
    (valid : reading.Valid) (ordered : lead.1 ≤ lead.2) :
    (appendLead reading lead).Valid :=
  ⟨valid.1, add_le_add valid.2 ordered⟩

def Calibration.biasRangeWithLead (calibration : Calibration) (deposition : ℚ) (lead : Band) : Band :=
  intersect calibration.terms.systematic (appendLead (calibration.biasReading deposition) lead).permitted

theorem Calibration.biasRangeWithLead_exact (calibration : Calibration) (deposition : ℚ)
    (lead : Band) (bias : ℝ) (leadOrdered : lead.1 ≤ lead.2)
    (readingOrdered : calibration.calibrated.lower ≤ calibration.calibrated.upper)
    (valid : calibration.terms.Valid) :
    bias ∈ realBand (calibration.biasRangeWithLead deposition lead) ↔
      bias ∈ realBand calibration.terms.systematic ∧
        ∃ material : ℝ, material - (deposition : ℝ) ∈ realBand lead ∧
          ∃ coordinate ∈ calibration.calibrated.realSupport,
            ∃ laboratory ∈ realBand calibration.terms.laboratory,
              ∃ reservoir ∈ realBand calibration.terms.reservoir,
                apparentAge calibration.timeAxis coordinate = material + laboratory + reservoir + bias := by
  let reading := calibration.biasReading deposition
  have readingValid : reading.Valid := calibration.biasReading_valid deposition valid
  rw [Calibration.biasRangeWithLead, mem_intersect,
    Reading.permitted_iff (appendLead_valid readingValid leadOrdered)]
  constructor
  · rintro ⟨biasBounds, combined, combinedBounds, measured⟩
    obtain ⟨residual, residualBounds, displacement, leadBounds, exactCombined⟩ :=
      (mem_sumBand reading.residual lead readingValid.2 leadOrdered combined).mp combinedBounds
    obtain ⟨lab, labBounds, res, resBounds, exactResidual⟩ :=
      (mem_sumBand calibration.terms.laboratory calibration.terms.reservoir valid.1 valid.2.2.1 residual).mp residualBounds
    obtain ⟨coordinate, coordinateBounds, exactAge⟩ :=
      ageBand_complete calibration.timeAxis calibration.calibrated readingOrdered measured
    change apparentAge calibration.timeAxis coordinate = (deposition : ℝ) + bias + combined at exactAge
    exact ⟨biasBounds, (deposition : ℝ) + displacement, by simpa using leadBounds,
      coordinate, coordinateBounds, lab, labBounds, res, resBounds, by linarith⟩
  · rintro ⟨biasBounds, material, leadBounds, coordinate, coordinateBounds, lab, labBounds, res, resBounds, measured⟩
    let residual := lab + res
    let displacement := material - (deposition : ℝ)
    have residualBounds : residual ∈ realBand reading.residual :=
      (mem_sumBand calibration.terms.laboratory calibration.terms.reservoir valid.1 valid.2.2.1 residual).mpr
        ⟨lab, labBounds, res, resBounds, rfl⟩
    refine ⟨biasBounds, residual + displacement,
      (mem_sumBand reading.residual lead readingValid.2 leadOrdered (residual + displacement)).mpr
        ⟨residual, residualBounds, displacement, leadBounds, rfl⟩, ?_⟩
    change (deposition : ℝ) + bias + (residual + displacement) ∈
        realBand (ageBand calibration.timeAxis calibration.calibrated)
    rw [show (deposition : ℝ) + bias + (residual + displacement) =
      apparentAge calibration.timeAxis coordinate by dsimp [residual, displacement]; linarith]
    exact ageBand_sound calibration.timeAxis calibration.calibrated readingOrdered coordinateBounds

def MechanismBasis.boundedLead : MechanismBasis → Option Band
  | .inSitu _ => some (0, 0)
  | .reworked _ lead => lead
  | .mixed _ _ => none

theorem MechanismBasis.boundedLead_ordered {mechanism : MechanismBasis} {lead : Band}
    (valid : mechanism.Valid) (enrolled : mechanism.boundedLead = some lead) : lead.1 ≤ lead.2 := by
  cases mechanism with
  | inSitu _ => cases enrolled; exact le_refl _
  | reworked _ registered =>
    change registered = some lead at enrolled
    subst registered
    exact valid.2
  | mixed _ _ => cases enrolled

theorem MechanismBasis.relates_of_boundedLead {mechanism : MechanismBasis} {lead : Band}
    (enrolled : mechanism.boundedLead = some lead) (material deposition : ℝ) :
    mechanism.mechanism.Relates material deposition ↔ material - deposition ∈ realBand lead := by
  cases mechanism with
  | inSitu _ =>
    cases enrolled
    simp only [MechanismBasis.mechanism, Mechanism.Relates, realBand, Set.mem_Icc, Rat.cast_zero]
    constructor
    · intro equal
      simp [equal]
    · rintro ⟨lower, upper⟩
      linarith
  | reworked _ registered =>
    change registered = some lead at enrolled
    subst registered
    rfl
  | mixed _ _ => cases enrolled

def DepositionMode.SupportsBias {basis mechanism} (mode : DepositionMode basis mechanism)
    (coefficients : Band) (parameter : ℚ) (bias : ℝ) : Prop :=
  bias ∈ realBand mode.material.registered.systematic.band ∧
    ∃ material : ℝ, mechanism.mechanism.Relates material (atCalibrationReal coefficients parameter) ∧
      ∃ coordinate ∈ mode.material.reading.calibrated.realSupport,
        ∃ laboratory ∈ realBand mode.material.registered.laboratory.band,
          ∃ reservoir ∈ realBand mode.material.registered.reservoir.band,
            apparentAge basis.timeAxis coordinate = material + laboratory + reservoir + bias

private def DepositionMode.boundedBiasRange {basis mechanism} (mode : DepositionMode basis mechanism)
    (coefficients : Band) (parameter : ℚ) : Option Band :=
  mechanism.boundedLead.map (fun lead =>
    mode.material.calibration.biasRangeWithLead (atCalibration coefficients parameter) lead)

private theorem atCalibration_cast (coefficients : Band) (parameter : ℚ) :
    (atCalibration coefficients parameter : ℝ) = atCalibrationReal coefficients parameter := by
  simp [atCalibration, atCalibrationReal]

private theorem DepositionMode.boundedBiasRange_exact {basis mechanism} (mode : DepositionMode basis mechanism)
    (valid : mechanism.Valid) (coefficients : Band) (parameter : ℚ) (bias : ℝ) {range : Band}
    (selected : mode.boundedBiasRange coefficients parameter = some range) :
    bias ∈ realBand range ↔ mode.SupportsBias coefficients parameter bias := by
  obtain ⟨lead, enrolled, exactRange⟩ := Option.map_eq_some_iff.mp selected
  subst range
  have exactBias := mode.material.calibration.biasRangeWithLead_exact (atCalibration coefficients parameter)
    lead bias (mechanism.boundedLead_ordered valid enrolled) mode.material.ordered_interval
    mode.material.valid_corrections
  rw [atCalibration_cast] at exactBias
  simpa only [DepositionMode.SupportsBias, ← mechanism.relates_of_boundedLead enrolled] using exactBias

private def MaterialMode.oneSidedBiasRange {basis} (mode : MaterialMode basis) (deposition : ℚ) : Band :=
  let lead := mode.impliedLead deposition
  if lead.1 ≤ lead.2 then mode.calibration.biasRangeWithLead deposition lead else (1, 0)

private theorem DepositionMode.oneSidedBiasRange_exact {basis warrant}
    (mode : DepositionMode basis (.reworked warrant none))
    (coefficients : Band) (parameter : ℚ) (bias : ℝ) :
    bias ∈ realBand (mode.material.oneSidedBiasRange (atCalibration coefficients parameter)) ↔
      mode.SupportsBias coefficients parameter bias := by
  let deposition := atCalibration coefficients parameter
  let lead := mode.material.impliedLead deposition
  have units : (deposition : ℝ) = atCalibrationReal coefficients parameter := atCalibration_cast _ _
  change bias ∈ realBand (if lead.1 ≤ lead.2 then mode.material.calibration.biasRangeWithLead deposition lead
    else (1, 0)) ↔ _
  by_cases feasible : lead.1 ≤ lead.2
  · rw [if_pos feasible, mode.material.calibration.biasRangeWithLead_exact deposition lead bias feasible
      mode.material.ordered_interval mode.material.valid_corrections]
    simp only [DepositionMode.SupportsBias, MechanismBasis.mechanism, Mechanism.Relates, ← units]
    constructor
    · rintro ⟨biasBounds, material, age, coordinate, within, lab, labBounds, res, resBounds, reading⟩
      have reworked :=
        (mode.material.impliedLead_exact deposition within labBounds resBounds biasBounds reading).mpr age
      exact ⟨biasBounds, material, reworked, coordinate, within, lab, labBounds, res, resBounds, reading⟩
    · rintro ⟨biasBounds, material, age, coordinate, within, lab, labBounds, res, resBounds, reading⟩
      have bounded :=
        (mode.material.impliedLead_exact deposition within labBounds resBounds biasBounds reading).mp age
      exact ⟨biasBounds, material, bounded, coordinate, within, lab, labBounds, res, resBounds, reading⟩
  · rw [if_neg feasible]
    constructor
    · intro empty
      have low : (1 : ℝ) ≤ bias := by simpa [realBand] using empty.1
      have high : bias ≤ (0 : ℝ) := by simpa [realBand] using empty.2
      exfalso
      linarith
    · rintro ⟨biasBounds, material, age, coordinate, within, lab, labBounds, res, resBounds, reading⟩
      have before : (deposition : ℝ) ≤ material := by
        rw [units]
        exact age
      have inLead := (mode.material.impliedLead_exact deposition within labBounds resBounds biasBounds reading).mp before
      exact False.elim (feasible (by exact_mod_cast inLead.1.trans inLead.2))

def DepositionMode.horizonBiasRange {basis mechanism} (mode : DepositionMode basis mechanism)
    (coefficients : Band) (parameter : ℚ) : Option Band :=
  match mechanism with
  | .reworked _ none => some (mode.material.oneSidedBiasRange (atCalibration coefficients parameter))
  | _ => mode.boundedBiasRange coefficients parameter

theorem DepositionMode.horizonBiasRange_exact {basis mechanism} (mode : DepositionMode basis mechanism)
    (valid : mechanism.Valid) (coefficients : Band) (parameter : ℚ) (bias : ℝ) {range : Band}
    (selected : mode.horizonBiasRange coefficients parameter = some range) :
    bias ∈ realBand range ↔ mode.SupportsBias coefficients parameter bias := by
  cases mechanism with
  | inSitu _ => exact mode.boundedBiasRange_exact valid coefficients parameter bias selected
  | mixed _ _ => cases selected
  | reworked _ lead =>
    cases lead with
    | some _ => exact mode.boundedBiasRange_exact valid coefficients parameter bias selected
    | none =>
      cases selected
      exact mode.oneSidedBiasRange_exact coefficients parameter bias

/-- An out-of-support parameter returns `none`. A supported parameter
retains explicit date absence and a separate range for each eligible mode. -/
def DateReadout.horizonBiasRanges
    {selected control basis limits reference raw mechanismBytes evidence mechanismLimits archive locationBytes}
    (readout : DateReadout selected control basis limits reference raw)
    (mechanism : CheckedMechanism selected.scope control selected.adoptedAt mechanismBytes evidence mechanismLimits)
    (horizon : CheckedHorizon selected.scope control.location archive locationBytes) (parameter : ℚ) :
    Option (Option (List (DepositionMode basis mechanism.decoded.val.basis × Option Band))) :=
  let support := horizon.projected.parameterSupport
  if support.1 ≤ parameter ∧ parameter ≤ support.2 then
    some ((readout.depositionModes mechanism).map (List.map fun mode =>
      (mode, mode.horizonBiasRange horizon.projected.coefficients parameter)))
  else none

#print axioms Calibration.biasRangeWithLead_exact
#print axioms DepositionMode.horizonBiasRange_exact

end GeoLean.Validation.DatedControls
