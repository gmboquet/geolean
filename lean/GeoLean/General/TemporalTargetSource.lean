import GeoLean.Wire.Fields
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Original-byte replay for one bounded temporal-target axis conversion.
The wrapper is verifier-owned. Lean strictly decodes a source target, a
 destination axis and a claimed converted target, then independently checks the
exact rational conversion and identity-relevant structural key. Averaging maps
remain declarations; no integral, chronology or physical calibration is computed. -/
namespace GeoLean.General.TemporalTargetSource
open GeoLean.Wire
open GeoLean.Wire.Fields

abbrev rational? := Fields.rational? 256

inductive TargetKind where
  | physicalTime | nominalAge | depth | instantaneousState | averagedState
  deriving DecidableEq

inductive AxisUnit where
  | year | kiloyear
  deriving DecidableEq

inductive Direction where
  | forward | reverse
  deriving DecidableEq

structure Axis where
  conventionId : String
  unit : AxisUnit
  direction : Direction
  epochOffset : ℚ
  sourceDigest : String
  deriving DecidableEq

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure AverageOperator where
  id : String
  domain : String
  lossContract : String
  deriving DecidableEq

structure Target where
  identifier : String
  kind : TargetKind
  dimension : List Int
  scale : ℚ
  axis : Option Axis
  support : Interval
  operator : Option AverageOperator
  deriving DecidableEq

/-- This is the exact structural payload of scicert-temporal-target/0.1 identity.
The SHA-256 serialization of this key remains a host encoding concern. -/
structure TargetKey where
  identifier : String
  kind : TargetKind
  dimension : List Int
  scale : ℚ
  canonicalSupport : Interval
  operator : Option AverageOperator
  deriving DecidableEq

structure Packet where
  target : Target
  destination : Axis
  converted : Target
  deriving DecidableEq

def string? : Value → Option String
  | .string value => some value
  | _ => none

def asciiLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def identifierTail (c : Char) : Bool :=
  asciiLetter c || ('0' ≤ c && c ≤ '9') ||
    c == '.' || c == '_' || c == ':' || c == '/' || c == '-'

def identifier? (value : Value) : Option String := do
  let text ← string? value
  match text.toList with
  | [] => none
  | first :: rest =>
    if asciiLetter first && rest.all identifierTail && text.toList.length ≤ 128 then
      some text
    else none

def digest? (value : Value) : Option String := do
  let text ← string? value
  if text.toList.take 7 == ['s','h','a','2','5','6',':'] && text.toList.length == 71 &&
      (text.toList.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    some text
  else none

def exponent? : Value → Option Int
  | .integer n => if -127 ≤ n ∧ n ≤ 127 then some n else none
  | _ => none

def decodeKind : Value → Option TargetKind
  | .string "physical-time" => some .physicalTime
  | .string "nominal-age" => some .nominalAge
  | .string "depth" => some .depth
  | .string "instantaneous-state" => some .instantaneousState
  | .string "averaged-state" => some .averagedState
  | _ => none

def decodeUnit : Value → Option AxisUnit
  | .string "year" => some .year
  | .string "kiloyear" => some .kiloyear
  | _ => none

def decodeDirection : Value → Option Direction
  | .string "forward" => some .forward
  | .string "reverse" => some .reverse
  | _ => none

def decodeAxis (value : Value) : Option Axis := do
  let fields ← object? ["convention_id", "canonical_meaning", "unit", "direction",
    "epoch_offset", "source_digest"] value
  let conventionId ← identifier? (← field? fields "convention_id")
  literal? "years-CE/v1" (← field? fields "canonical_meaning")
  some ⟨conventionId, ← decodeUnit (← field? fields "unit"),
    ← decodeDirection (← field? fields "direction"),
    ← rational? (← field? fields "epoch_offset"),
    ← digest? (← field? fields "source_digest")⟩

def decodeInterval (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  some ⟨← rational? (← field? fields "lower"), ← rational? (← field? fields "upper")⟩

def decodeOperator (value : Value) : Option AverageOperator := do
  let fields ← object? ["id", "domain", "loss_contract"] value
  some ⟨← identifier? (← field? fields "id"), ← digest? (← field? fields "domain"),
    ← identifier? (← field? fields "loss_contract")⟩

def timeDimension : List Int := [0, 0, 1, 0, 0, 0, 0]
def lengthDimension : List Int := [1, 0, 0, 0, 0, 0, 0]

def Target.Valid (target : Target) : Prop :=
  target.dimension.length = 7 ∧ target.scale ≠ 0 ∧ target.support.lower ≤ target.support.upper ∧
    match target.kind with
    | .physicalTime | .nominalAge =>
      target.dimension = timeDimension ∧ target.axis.isSome ∧ target.operator.isNone
    | .depth => target.dimension = lengthDimension ∧ target.axis.isNone ∧ target.operator.isNone
    | .instantaneousState =>
      target.axis.isSome ∧ target.support.lower = target.support.upper ∧ target.operator.isNone
    | .averagedState =>
      target.axis.isSome ∧ target.support.lower < target.support.upper ∧ target.operator.isSome

instance (target : Target) : Decidable target.Valid := by
  unfold Target.Valid
  cases target.kind <;> infer_instance

private def decodeTargetFields (value : Value) : Option Target := do
  let fields ← object? ["id", "kind", "dimension", "scale", "axis", "support", "operator"] value
  let identifier ← identifier? (← field? fields "id")
  let kind ← decodeKind (← field? fields "kind")
  let dimension ← array? exponent? (← field? fields "dimension")
  let scale ← rational? (← field? fields "scale")
  let axis ← match ← field? fields "axis" with
    | .null => some none
    | axis => do some (some (← decodeAxis axis))
  let support ← decodeInterval (← field? fields "support")
  let operator ← match kind, ← field? fields "operator" with
    | .averagedState, operator => do some (some (← decodeOperator operator))
    | _, .null => some none
    | _, _ => none
  return ⟨identifier, kind, dimension, scale, axis, support, operator⟩

def decodeTarget (value : Value) : Option Target :=
  (decodeTargetFields value).filter (fun target => decide target.Valid)

def Axis.scale (axis : Axis) : ℚ :=
  match axis.unit with | .year => 1 | .kiloyear => 1000

def Axis.sign (axis : Axis) : ℚ :=
  match axis.direction with | .forward => 1 | .reverse => -1

def Axis.toCanonical (axis : Axis) (value : ℚ) : ℚ :=
  axis.epochOffset + axis.sign * axis.scale * value

def Axis.fromCanonical (axis : Axis) (value : ℚ) : ℚ :=
  axis.sign * (value - axis.epochOffset) / axis.scale

/-- Exact real interpretation of the original epoch, direction and unit. -/
noncomputable def Axis.toCanonicalReal (axis : Axis) (value : ℝ) : ℝ :=
  (axis.epochOffset : ℝ) + (axis.sign : ℝ) * (axis.scale : ℝ) * value

noncomputable def Axis.fromCanonicalReal (axis : Axis) (value : ℝ) : ℝ :=
  (axis.sign : ℝ) * (value - (axis.epochOffset : ℝ)) / (axis.scale : ℝ)

theorem Axis.toCanonicalReal_rational (axis : Axis) (value : ℚ) :
    axis.toCanonicalReal (value : ℝ) = (axis.toCanonical value : ℝ) := by
  simp [Axis.toCanonicalReal, Axis.toCanonical]

theorem Axis.fromCanonicalReal_rational (axis : Axis) (value : ℚ) :
    axis.fromCanonicalReal (value : ℝ) = (axis.fromCanonical value : ℝ) := by
  simp [Axis.fromCanonicalReal, Axis.fromCanonical]

theorem Axis.from_toCanonicalReal (axis : Axis) (value : ℝ) :
    axis.fromCanonicalReal (axis.toCanonicalReal value) = value := by
  obtain ⟨_, unit, direction, _, _⟩ := axis
  cases unit <;> cases direction <;>
    norm_num [Axis.fromCanonicalReal, Axis.toCanonicalReal, Axis.scale, Axis.sign]

theorem Axis.to_fromCanonicalReal (axis : Axis) (value : ℝ) :
    axis.toCanonicalReal (axis.fromCanonicalReal value) = value := by
  obtain ⟨_, unit, direction, _, _⟩ := axis
  cases unit <;> cases direction <;>
    norm_num [Axis.fromCanonicalReal, Axis.toCanonicalReal, Axis.scale, Axis.sign] <;> ring

theorem Axis.continuous_toCanonicalReal (axis : Axis) : Continuous axis.toCanonicalReal := by
  unfold Axis.toCanonicalReal
  fun_prop

theorem Axis.continuous_fromCanonicalReal (axis : Axis) : Continuous axis.fromCanonicalReal := by
  unfold Axis.fromCanonicalReal
  fun_prop

/-- The real conversion retains the original epoch and orientation of each axis. -/
noncomputable def Axis.convertReal (source destination : Axis) : ℝ → ℝ :=
  destination.fromCanonicalReal ∘ source.toCanonicalReal

theorem Axis.continuous_convertReal (source destination : Axis) :
    Continuous (source.convertReal destination) :=
  destination.continuous_fromCanonicalReal.comp source.continuous_toCanonicalReal

theorem Axis.canonical_convertReal (source destination : Axis) :
    destination.toCanonicalReal ∘ source.convertReal destination = source.toCanonicalReal := by
  funext value
  exact destination.to_fromCanonicalReal (source.toCanonicalReal value)

/-- The selected law represents the same actual uncertainty in canonical time. -/
theorem Axis.map_canonical_converted_law (source destination : Axis)
    (law : MeasureTheory.Measure ℝ) :
    MeasureTheory.Measure.map destination.toCanonicalReal
        (MeasureTheory.Measure.map (source.convertReal destination) law) =
      MeasureTheory.Measure.map source.toCanonicalReal law := by
  rw [MeasureTheory.Measure.map_map destination.continuous_toCanonicalReal.measurable
    (source.continuous_convertReal destination).measurable, source.canonical_convertReal destination]

def Interval.realSupport (bounds : Interval) : Set ℝ :=
  Set.Icc (bounds.lower : ℝ) (bounds.upper : ℝ)

theorem Axis.toCanonicalReal_le_forward {axis : Axis} (direction : axis.direction = .forward)
    {left right : ℝ} :
    axis.toCanonicalReal left ≤ axis.toCanonicalReal right ↔ left ≤ right := by
  obtain ⟨_, unit, orientation, _, _⟩ := axis
  change orientation = .forward at direction
  subst orientation
  cases unit <;> norm_num [Axis.toCanonicalReal, Axis.scale, Axis.sign]

theorem Axis.toCanonicalReal_le_reverse {axis : Axis} (direction : axis.direction = .reverse)
    {left right : ℝ} :
    axis.toCanonicalReal left ≤ axis.toCanonicalReal right ↔ right ≤ left := by
  obtain ⟨_, unit, orientation, _, _⟩ := axis
  change orientation = .reverse at direction
  subst orientation
  cases unit <;> norm_num [Axis.toCanonicalReal, Axis.scale, Axis.sign] <;>
    constructor <;> intro compared <;> linarith

theorem Axis.image_realSupport (axis : Axis) (bounds : Interval)
    (ordered : bounds.lower ≤ bounds.upper) :
    axis.toCanonicalReal '' bounds.realSupport =
      Set.Icc (min (axis.toCanonicalReal bounds.lower) (axis.toCanonicalReal bounds.upper))
        (max (axis.toCanonicalReal bounds.lower) (axis.toCanonicalReal bounds.upper)) := by
  have endpoints : (bounds.lower : ℝ) ≤ bounds.upper := by exact_mod_cast ordered
  cases direction : axis.direction
  · have imageOrder : axis.toCanonicalReal bounds.lower ≤ axis.toCanonicalReal bounds.upper :=
      (axis.toCanonicalReal_le_forward direction).mpr endpoints
    rw [min_eq_left imageOrder, max_eq_right imageOrder]
    ext value
    constructor
    · rintro ⟨original, originalBounds, rfl⟩
      exact ⟨(axis.toCanonicalReal_le_forward direction).mpr originalBounds.1,
        (axis.toCanonicalReal_le_forward direction).mpr originalBounds.2⟩
    · intro mappedBounds
      refine ⟨axis.fromCanonicalReal value, ?_, axis.to_fromCanonicalReal value⟩
      refine ⟨(axis.toCanonicalReal_le_forward direction).mp ?_,
        (axis.toCanonicalReal_le_forward direction).mp ?_⟩
      · simpa only [axis.to_fromCanonicalReal] using mappedBounds.1
      · simpa only [axis.to_fromCanonicalReal] using mappedBounds.2
  · have imageOrder : axis.toCanonicalReal bounds.upper ≤ axis.toCanonicalReal bounds.lower :=
      (axis.toCanonicalReal_le_reverse direction).mpr endpoints
    rw [min_eq_right imageOrder, max_eq_left imageOrder]
    ext value
    constructor
    · rintro ⟨original, originalBounds, rfl⟩
      exact ⟨(axis.toCanonicalReal_le_reverse direction).mpr originalBounds.2,
        (axis.toCanonicalReal_le_reverse direction).mpr originalBounds.1⟩
    · intro mappedBounds
      refine ⟨axis.fromCanonicalReal value, ?_, axis.to_fromCanonicalReal value⟩
      refine ⟨(axis.toCanonicalReal_le_reverse direction).mp ?_,
        (axis.toCanonicalReal_le_reverse direction).mp ?_⟩
      · simpa only [axis.to_fromCanonicalReal] using mappedBounds.2
      · simpa only [axis.to_fromCanonicalReal] using mappedBounds.1

def ordered (first second : ℚ) : Interval :=
  ⟨min first second, max first second⟩

def Target.canonicalSupport (target : Target) : Interval :=
  match target.axis with
  | none => target.support
  | some axis => ordered (axis.toCanonical target.support.lower) (axis.toCanonical target.support.upper)

def Target.realSupport (target : Target) : Set ℝ :=
  match target.axis with
  | none => target.support.realSupport
  | some axis => axis.toCanonicalReal '' target.support.realSupport

theorem Target.realSupport_canonical (target : Target) (orderedBounds : target.support.lower ≤ target.support.upper) :
    target.realSupport = target.canonicalSupport.realSupport := by
  cases axisSource : target.axis with
  | none => simp [Target.realSupport, Target.canonicalSupport, axisSource]
  | some axis =>
    simp only [Target.realSupport, Target.canonicalSupport, axisSource]
    rw [axis.image_realSupport target.support orderedBounds]
    simp only [Interval.realSupport, ordered, Rat.cast_min, Rat.cast_max, Axis.toCanonicalReal_rational]

def Target.key (target : Target) : TargetKey :=
  ⟨target.identifier, target.kind, target.dimension, target.scale, target.canonicalSupport, target.operator⟩

def convert (target : Target) (destination : Axis) : Option Target :=
  match target.axis with
  | none => none
  | some _ =>
    let canonical := target.canonicalSupport
    some { target with
      axis := some destination
      support := ordered (destination.fromCanonical canonical.lower)
        (destination.fromCanonical canonical.upper) }

/-- Acceptance includes both exact conversion and the two semantic invariants.
The explicit checks make these invariants part of every per-input kernel proof. -/
def Packet.ValidConversion (packet : Packet) : Prop :=
  match convert packet.target packet.destination with
  | none => False
  | some converted =>
    converted = packet.converted ∧
      converted.canonicalSupport = packet.target.canonicalSupport ∧
      converted.key = packet.target.key

instance (packet : Packet) : Decidable packet.ValidConversion := by
  unfold Packet.ValidConversion
  split <;> infer_instance

def decodePacket (value : Value) : Option Packet := do
  let fields ← object? ["format", "target", "destination", "converted"] value
  literal? "scicert-temporal-target-conversion/0.1" (← field? fields "format")
  some ⟨← decodeTarget (← field? fields "target"), ← decodeAxis (← field? fields "destination"),
    ← decodeTarget (← field? fields "converted")⟩

def decodeValidPacket (value : Value) : Option Packet :=
  match decodePacket value with
  | none => none
  | some packet => if packet.ValidConversion then some packet else none

def decodeReplay (value : Value) : Option Target := do
  let packet ← decodeValidPacket value
  some packet.converted

abbrev decodeBytes := @Fields.decodeBytes

theorem rational_has_text_meaning {value : Value} {q : ℚ}
    (accepted : rational? value = some q) :
    ∃ text, value = .string text ∧ NumericText.RationalText 256 text q :=
  Fields.rational_has_text_meaning accepted

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

theorem decodeValidPacket_identity {value packet}
    (accepted : decodeValidPacket value = some packet) : packet.ValidConversion := by
  unfold decodeValidPacket at accepted
  split at accepted
  next => contradiction
  next decoded source =>
    split at accepted
    next valid =>
      have exact_packet : decoded = packet := Option.some.inj accepted
      cases exact_packet
      exact valid
    next => contradiction

theorem decodeBytes_valid {bytes limits packet}
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet) : packet.ValidConversion := by
  obtain ⟨source, _, _, decoded⟩ := decodeBytes_sound accepted
  exact decodeValidPacket_identity decoded

theorem decodeTarget_valid {value target} (accepted : decodeTarget value = some target) :
    target.Valid := by
  unfold decodeTarget at accepted
  exact of_decide_eq_true (Option.filter_eq_some_iff.mp accepted).2

theorem decodePacket_targets_valid {value packet} (accepted : decodePacket value = some packet) :
    packet.target.Valid ∧ packet.converted.Valid := by
  simp [decodePacket, Option.bind_eq_some_iff] at accepted
  rcases accepted with ⟨_, _, _, _, _, _, _, _, targetDecoded,
    _, _, _, _, _, _, _, convertedDecoded, original⟩
  cases original
  exact ⟨decodeTarget_valid targetDecoded, decodeTarget_valid convertedDecoded⟩

theorem decodeValidPacket_targets_valid {value packet}
    (accepted : decodeValidPacket value = some packet) :
    packet.target.Valid ∧ packet.converted.Valid := by
  unfold decodeValidPacket at accepted
  split at accepted
  · contradiction
  · rename_i decoded source
    split at accepted
    · cases accepted
      exact decodePacket_targets_valid source
    · contradiction

theorem decodeBytes_realSupport_exact {bytes limits packet}
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet) :
    packet.target.realSupport = packet.converted.realSupport ∧
      packet.target.kind = packet.converted.kind ∧ packet.target.operator = packet.converted.operator := by
  obtain ⟨value, _, _, decoded⟩ := decodeBytes_sound accepted
  have validated := decodeValidPacket_identity decoded
  obtain ⟨sourceValid, convertedValid⟩ := decodeValidPacket_targets_valid decoded
  unfold Packet.ValidConversion at validated
  split at validated
  · contradiction
  · obtain ⟨rfl, support, key⟩ := validated
    refine ⟨?_, congrArg TargetKey.kind key.symm, congrArg TargetKey.operator key.symm⟩
    rw [Target.realSupport_canonical _ sourceValid.2.2.1,
      Target.realSupport_canonical _ convertedValid.2.2.1, support]

theorem Packet.ValidConversion.exact_axes {packet : Packet} (valid : packet.ValidConversion) :
    ∃ sourceAxis, packet.target.axis = some sourceAxis ∧
      packet.converted.axis = some packet.destination := by
  cases source : packet.target.axis with
  | none => simp [Packet.ValidConversion, convert, source] at valid
  | some axis =>
    have admitted := valid
    simp only [Packet.ValidConversion, convert, source] at admitted
    exact ⟨axis, rfl, congrArg Target.axis admitted.1.symm⟩

theorem decodeBytes_temporal_law_exact {bytes limits packet}
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet)
    (law : MeasureTheory.Measure ℝ) :
    ∃ sourceAxis, packet.target.axis = some sourceAxis ∧
      packet.converted.axis = some packet.destination ∧
      packet.target.realSupport = packet.converted.realSupport ∧
      MeasureTheory.Measure.map packet.destination.toCanonicalReal
          (MeasureTheory.Measure.map (sourceAxis.convertReal packet.destination) law) =
        MeasureTheory.Measure.map sourceAxis.toCanonicalReal law := by
  obtain ⟨axis, source, destination⟩ := (decodeBytes_valid accepted).exact_axes
  exact ⟨axis, source, destination, (decodeBytes_realSupport_exact accepted).1,
    axis.map_canonical_converted_law packet.destination law⟩

/-- The selected uniform observation averages the supplied canonical-time field. -/
noncomputable def Target.uniformCanonicalMean (target : Target) (field : ℝ → ℝ) : ℝ :=
  (MeasureTheory.volume target.realSupport).toReal⁻¹ *
    ∫ time in target.realSupport, field time

theorem decodeBytes_uniformCanonicalMean_exact {bytes limits packet}
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet)
    (mode : packet.target.kind = .averagedState)
    (operator : AverageOperator) (selected : packet.target.operator = some operator)
    (field : ℝ → ℝ) (integrable : MeasureTheory.IntegrableOn field packet.target.realSupport)
    (positive : 0 < (MeasureTheory.volume packet.target.realSupport).toReal) :
    packet.converted.kind = .averagedState ∧ packet.converted.operator = some operator ∧
      MeasureTheory.IntegrableOn field packet.converted.realSupport ∧
      0 < (MeasureTheory.volume packet.converted.realSupport).toReal ∧
      packet.target.uniformCanonicalMean field = packet.converted.uniformCanonicalMean field := by
  obtain ⟨sameRegion, sameKind, sameOperator⟩ := decodeBytes_realSupport_exact accepted
  refine ⟨sameKind.symm.trans mode, sameOperator.symm.trans selected, ?_, ?_, ?_⟩
  · rwa [← sameRegion]
  · rwa [← sameRegion]
  · simp only [Target.uniformCanonicalMean, sameRegion]

/-- The admitted averaged support has positive finite real duration. -/
theorem Target.averaged_realSupport_measure (target : Target) (valid : target.Valid)
    (kind : target.kind = .averagedState) :
    0 < (MeasureTheory.volume target.realSupport).toReal ∧
      MeasureTheory.volume target.realSupport < ⊤ := by
  have required := valid.2.2.2
  rw [kind] at required
  have bounds : target.support.lower < target.support.upper := required.2.1
  cases originalAxis : target.axis with
  | none => simp [originalAxis] at required
  | some axis =>
    let first := axis.toCanonicalReal target.support.lower
    let last := axis.toCanonicalReal target.support.upper
    have distinct : first ≠ last := by
      intro same
      have original := congrArg axis.fromCanonicalReal same
      change axis.fromCanonicalReal (axis.toCanonicalReal target.support.lower) =
        axis.fromCanonicalReal (axis.toCanonicalReal target.support.upper) at original
      rw [axis.from_toCanonicalReal, axis.from_toCanonicalReal] at original
      exact (ne_of_lt (by exact_mod_cast bounds : (target.support.lower : ℝ) < target.support.upper)) original
    have width : 0 < max first last - min first last := by
      rcases lt_or_gt_of_ne distinct with increasing | decreasing
      · rw [max_eq_right increasing.le, min_eq_left increasing.le]
        exact sub_pos.mpr increasing
      · rw [max_eq_left decreasing.le, min_eq_right decreasing.le]
        exact sub_pos.mpr decreasing
    simp only [Target.realSupport, originalAxis]
    rw [axis.image_realSupport target.support bounds.le, Real.volume_Icc,
      ENNReal.toReal_ofReal (le_of_lt width)]
    exact ⟨width, ENNReal.ofReal_lt_top⟩

theorem decodeBytes_admittedUniformMean_exact {bytes limits packet}
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet)
    (mode : packet.target.kind = .averagedState)
    (operator : AverageOperator) (selected : packet.target.operator = some operator)
    (field : ℝ → ℝ) (integrable : MeasureTheory.IntegrableOn field packet.target.realSupport) :
    packet.converted.kind = .averagedState ∧ packet.converted.operator = some operator ∧
      MeasureTheory.IntegrableOn field packet.converted.realSupport ∧
      0 < (MeasureTheory.volume packet.converted.realSupport).toReal ∧
      packet.target.uniformCanonicalMean field = packet.converted.uniformCanonicalMean field := by
  obtain ⟨_, _, _, decoded⟩ := decodeBytes_sound accepted
  have valid := (decodeValidPacket_targets_valid decoded).1
  exact decodeBytes_uniformCanonicalMean_exact accepted mode operator selected field integrable
    (packet.target.averaged_realSupport_measure valid mode).1

/-- Byte-indexed meaning retains strict grammar/resource acceptance and the full
native conversion, not merely a source digest or host-computed target. -/
def Meaning (packet : List UInt8) (limits : Limits) (requested : Target) : Prop :=
  ∃ source, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeReplay source = some requested

theorem decodeReplay_sound {packet limits requested}
    (accepted : decodeBytes decodeReplay packet limits = some requested) :
    Meaning packet limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound accepted
  exact ⟨source, grammar, resources, decoded⟩

structure OriginalCertificate (packet : List UInt8) (limits : Limits)
    (requested : Target) where
  result : Target
  packet_decoded : decodeBytes decodeReplay packet limits = some result
  exact_result : result = requested

theorem OriginalCertificate.source_meaning {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := by
  rw [← certificate.exact_result]
  exact decodeReplay_sound certificate.packet_decoded

theorem OriginalCertificate.sound {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := certificate.source_meaning

#print axioms rational_has_text_meaning
#print axioms decodeBytes_sound
#print axioms decodeValidPacket_identity
#print axioms decodeBytes_valid
#print axioms decodeReplay_sound
#print axioms OriginalCertificate.source_meaning
#print axioms OriginalCertificate.sound
#print axioms Axis.toCanonicalReal_rational
#print axioms Axis.fromCanonicalReal_rational
#print axioms Axis.from_toCanonicalReal
#print axioms Axis.to_fromCanonicalReal
#print axioms Axis.continuous_convertReal
#print axioms Axis.canonical_convertReal
#print axioms Axis.map_canonical_converted_law
#print axioms Axis.toCanonicalReal_le_forward
#print axioms Axis.toCanonicalReal_le_reverse
#print axioms Axis.image_realSupport
#print axioms Target.realSupport_canonical
#print axioms decodeBytes_realSupport_exact
#print axioms Packet.ValidConversion.exact_axes
#print axioms decodeBytes_temporal_law_exact
#print axioms decodeBytes_uniformCanonicalMean_exact
#print axioms Target.averaged_realSupport_measure
#print axioms decodeBytes_admittedUniformMean_exact

end GeoLean.General.TemporalTargetSource
