import GeoLean.Validation.QuantitativeValidationSource
import GeoLean.Validation.SharedBiasOriginals

/-! Bind the exact covariance assessment to the separately selected original
observation, operator and calibration roles for each measurement. -/
namespace GeoLean.Validation.MeasurementCovarianceBinding

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open QuantitativeValidationSource (Packet decodeValidPacket)
open SharedBiasOriginals (Decoded Document)

structure Frame where
  observation : SourceIndex
  operator : SourceIndex
  calibration : SourceIndex
  unit : List Int

structure FrameOriginals where
  observation : Document
  operator : Document
  calibration : Document

def FrameOriginals.Binds (originals : FrameOriginals) (frame : Frame) : Prop :=
  originals.observation.Binds frame.observation ∧ originals.operator.Binds frame.operator ∧
  originals.calibration.Binds frame.calibration

instance (originals : FrameOriginals) (frame : Frame) : Decidable (originals.Binds frame) := by
  unfold FrameOriginals.Binds
  infer_instance

structure Selection where
  assessment : SourceIndex
  calibration : Frame
  validation : Frame

private def dimension? : Value → Option Int
  | .integer value => some value
  | _ => none

private def checkFrame (frame : Frame) : Value → Option Unit
  | .object fields => do
    Fields.literal? frame.observation.digest (← Fields.field? fields "source_digest")
    Fields.literal? frame.operator.digest (← Fields.field? fields "operator_digest")
    Fields.literal? frame.calibration.digest (← Fields.field? fields "calibration_digest")
    let unit ← Fields.field? fields "unit" >>= Fields.array? dimension?
    guard (unit = frame.unit)
  | _ => none

/-- Check the exact field meanings on the ordered calibration/validation wire.
    Shared source assets may still be selected explicitly for distinct roles. -/
def checkFrames (selected : Selection) : Value → Option Unit
  | .object fields => do
    let .array [calibration, validation] ← Fields.field? fields "measurements" | none
    checkFrame selected.calibration calibration
    checkFrame selected.validation validation
  | _ => none

structure CheckedFrame (selected : Selection) where
  value : Value
  packet : Packet
  decodedPacket : decodeValidPacket value = some packet
  exactFrames : checkFrames selected value = some ()

def decodeFrame (selected : Selection) (value : Value) : Option (CheckedFrame selected) :=
  match decoded : decodeValidPacket value, frames : checkFrames selected value with
  | some packet, some () => some ⟨value, packet, decoded, frames⟩
  | _, _ => none

structure CheckedOriginal (selected : Selection) (assessment : Document)
    (calibration validation : FrameOriginals) (limits : Limits) where
  exactAssessment : assessment.Binds selected.assessment
  exactCalibration : calibration.Binds selected.calibration
  exactValidation : validation.Binds selected.validation
  checked : Decoded (decodeFrame selected) assessment limits

/-- The host independently authenticates the selection and measures each
    original. This proof receipt links those bounded payloads to the checked
    matrices. The physical warrant for a common field law is a premise. -/
def checkOriginal (selected : Selection) (assessment : Document)
    (calibration validation : FrameOriginals) (limits : Limits) :
    Option (CheckedOriginal selected assessment calibration validation limits) :=
  if originals : assessment.Binds selected.assessment ∧ calibration.Binds selected.calibration ∧
      validation.Binds selected.validation then
    match decoded : Fields.decodeBytes (decodeFrame selected) assessment.contents limits with
    | some checked => some ⟨originals.1, originals.2.1, originals.2.2, ⟨checked, decoded⟩⟩
    | none => none
  else none

theorem CheckedOriginal.covarianceContext {selected assessment calibration validation limits}
    (accepted : CheckedOriginal selected assessment calibration validation limits) :
    (∃ value, Grammar.ByteDocument assessment.contents value ∧
      Grammar.Admissible limits assessment.contents value ∧
      decodeFrame selected value = some accepted.checked.val) ∧
    assessment.Binds selected.assessment ∧ calibration.Binds selected.calibration ∧
    validation.Binds selected.validation ∧ accepted.checked.val.packet.CheckedCovariances :=
  ⟨Fields.decodeBytes_sound accepted.checked.property, accepted.exactAssessment,
    accepted.exactCalibration, accepted.exactValidation,
    QuantitativeValidationSource.decodeValidPacket_covariances accepted.checked.val.decodedPacket⟩

#print axioms CheckedOriginal.covarianceContext

end GeoLean.Validation.MeasurementCovarianceBinding
