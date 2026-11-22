import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic
import GeoLean.General.ScientificTypes
import GeoLean.Scientific.Measures
import GeoLean.Wire.Fields

/-! Exact finite observation and limiting relations for one regulated model. -/
namespace GeoLean.Dynamics.ModelRelationLimits

open Filter Set
open GeoLean.General (SourceIndex)

def regulated {Scalar : Type*} [Field Scalar] (regulator cutoff : Scalar) : Scalar :=
  regulator * cutoff / (1 + regulator * cutoff)

theorem regulated_cast (regulator cutoff : ℚ) :
    ((regulated regulator cutoff : ℚ) : ℝ) = regulated (regulator : ℝ) (cutoff : ℝ) := by
  simp only [regulated, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one]

theorem remove_regulator_at_fixed_cutoff (cutoff : ℝ) :
    Tendsto (fun regulator => regulated regulator cutoff) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
  have numerator : Continuous fun regulator : ℝ => regulator * cutoff :=
    continuous_id.mul continuous_const
  have denominator : Continuous fun regulator : ℝ => 1 + regulator * cutoff :=
    continuous_const.add numerator
  have response := numerator.continuousAt.div (a := (0 : ℝ)) denominator.continuousAt (by norm_num)
  simpa [regulated] using response.tendsto.mono_left nhdsWithin_le_nhds

theorem raise_cutoff_at_fixed_regulator {regulator : ℝ} (positive : 0 < regulator) :
    Tendsto (fun cutoff => regulated regulator cutoff) atTop (nhds (1 : ℝ)) := by
  have diverges : Tendsto (fun cutoff : ℝ => 1 + regulator * cutoff) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop positive tendsto_id)
  have inverse : Tendsto (fun cutoff : ℝ => (1 + regulator * cutoff)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp diverges
  have constant : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have approaches : Tendsto (fun cutoff : ℝ => 1 - (1 + regulator * cutoff)⁻¹) atTop (nhds 1) := by
    simpa only [sub_zero] using constant.sub inverse
  apply approaches.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with cutoff domain
  have denominator : (1 + regulator * cutoff) ≠ 0 := by positivity
  unfold regulated
  field_simp [denominator]
  ring

inductive LimitOrder where
  | regulatorThenCutoff
  | cutoffThenRegulator
  deriving DecidableEq

def LimitOrder.value : LimitOrder → ℚ
  | .regulatorThenCutoff => 0
  | .cutoffThenRegulator => 1

/-- Each outer limit is taken on the actual family of inner limits for that
order. A finite observation has no premise that supplies this relation. -/
def LimitOrder.Holds (order : LimitOrder) (result : ℝ) : Prop :=
  match order with
  | .regulatorThenCutoff =>
    ∃ inner : ℝ → ℝ,
      (∀ cutoff, Tendsto (fun regulator => regulated regulator cutoff)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (inner cutoff))) ∧
      Tendsto inner atTop (nhds result)
  | .cutoffThenRegulator =>
    ∃ inner : ℝ → ℝ,
      (∀ regulator > 0, Tendsto (fun cutoff => regulated regulator cutoff)
        atTop (nhds (inner regulator))) ∧
      Tendsto inner (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds result)

theorem LimitOrder.exact (order : LimitOrder) (result : ℝ) :
    order.Holds result ↔ result = (order.value : ℝ) := by
  cases order with
  | regulatorThenCutoff =>
    simp only [LimitOrder.value, Rat.cast_zero]
    constructor
    · rintro ⟨inner, fixed, limit⟩
      have constant : inner = fun _ => 0 :=
        funext (fun cutoff => tendsto_nhds_unique (fixed cutoff) (remove_regulator_at_fixed_cutoff cutoff))
      rw [constant] at limit
      exact tendsto_nhds_unique limit tendsto_const_nhds
    · rintro rfl
      exact ⟨fun _ => 0, remove_regulator_at_fixed_cutoff, tendsto_const_nhds⟩
  | cutoffThenRegulator =>
    simp only [LimitOrder.value, Rat.cast_one]
    constructor
    · rintro ⟨inner, fixed, limit⟩
      have constant : inner =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)] fun _ => 1 := by
        filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)] with regulator positive
        exact tendsto_nhds_unique (fixed regulator positive) (raise_cutoff_at_fixed_regulator positive)
      exact tendsto_nhds_unique (limit.congr' constant) tendsto_const_nhds
    · rintro rfl
      exact ⟨fun _ => 1, fun _ positive => raise_cutoff_at_fixed_regulator positive, tendsto_const_nhds⟩

theorem iterated_limits_do_not_commute :
    ¬ ∃ result, LimitOrder.regulatorThenCutoff.Holds result ∧ LimitOrder.cutoffThenRegulator.Holds result := by
  rintro ⟨result, first, second⟩
  have zero := (LimitOrder.exact .regulatorThenCutoff result).mp first
  have one := (LimitOrder.exact .cutoffThenRegulator result).mp second
  norm_num [LimitOrder.value] at zero one
  linarith

/-- Static coupled source syntax. The optional independent equality is an
additional constraint on the first component and can be inconsistent. -/
structure StaticSystem where
  total : ℚ
  difference : ℚ
  fixedLeft : Option ℚ
  deriving DecidableEq

def StaticSystem.candidate (system : StaticSystem) : ℚ × ℚ :=
  ((system.total + system.difference) / 2, (system.total - system.difference) / 2)

def StaticSystem.Compatible (system : StaticSystem) : Prop :=
  match system.fixedLeft with
  | none => True
  | some left => system.candidate.1 = left

instance (system : StaticSystem) : Decidable system.Compatible := by
  cases pinned : system.fixedLeft <;> simp only [StaticSystem.Compatible, pinned] <;> infer_instance

def StaticSystem.Holds (system : StaticSystem) (value : ℝ × ℝ) : Prop :=
  value.1 + value.2 = (system.total : ℝ) ∧ value.1 - value.2 = (system.difference : ℝ) ∧
  match system.fixedLeft with
  | none => True
  | some left => value.1 = (left : ℝ)

noncomputable def StaticSystem.realCandidate (system : StaticSystem) : ℝ × ℝ :=
  ((system.candidate.1 : ℝ), (system.candidate.2 : ℝ))

theorem StaticSystem.exact {system : StaticSystem} {value : ℝ × ℝ} :
    system.Holds value ↔ value = system.realCandidate ∧ system.Compatible := by
  have rows : system.realCandidate.1 + system.realCandidate.2 = (system.total : ℝ) ∧
      system.realCandidate.1 - system.realCandidate.2 = (system.difference : ℝ) := by
    constructor <;> simp only [StaticSystem.realCandidate, StaticSystem.candidate, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_sub] <;> ring
  constructor
  · rintro ⟨sum, difference, pinned⟩
    have exactValue : value = system.realCandidate := by
      apply Prod.ext
      · linarith only [sum, difference, rows.1, rows.2]
      · linarith only [sum, difference, rows.1, rows.2]
    refine ⟨exactValue, ?_⟩
    rw [exactValue] at pinned
    cases fixed : system.fixedLeft with
    | none => simp only [StaticSystem.Compatible, fixed]
    | some left =>
      simp only [fixed, StaticSystem.realCandidate] at pinned
      simp only [StaticSystem.Compatible, fixed]
      exact_mod_cast pinned
  · rintro ⟨rfl, compatible⟩
    refine ⟨rows.1, rows.2, ?_⟩
    cases fixed : system.fixedLeft with
    | none => exact True.intro
    | some left =>
      change (system.candidate.1 : ℝ) = (left : ℝ)
      simp only [StaticSystem.Compatible, fixed] at compatible
      exact_mod_cast compatible

inductive StaticAnswer where
  | solution (left right : ℚ)
  | infeasible
  deriving DecidableEq

def StaticSystem.answer (system : StaticSystem) : StaticAnswer :=
  if system.Compatible then .solution system.candidate.1 system.candidate.2 else .infeasible

def StaticAnswer.Sound (answer : StaticAnswer) (system : StaticSystem) : Prop :=
  match answer with
  | .solution left right =>
    system.Holds ((left : ℝ), (right : ℝ)) ∧
      ∀ value, system.Holds value → value = ((left : ℝ), (right : ℝ))
  | .infeasible => ¬ ∃ value, system.Holds value

theorem StaticSystem.answer_sound (system : StaticSystem) : system.answer.Sound system := by
  by_cases compatible : system.Compatible
  · simp only [StaticSystem.answer, if_pos compatible, StaticAnswer.Sound]
    exact ⟨StaticSystem.exact.mpr ⟨rfl, compatible⟩, fun _ holds => (StaticSystem.exact.mp holds).1⟩
  · simp only [StaticSystem.answer, if_neg compatible, StaticAnswer.Sound]
    exact fun ⟨_, holds⟩ => compatible (StaticSystem.exact.mp holds).2

inductive Mode where
  | finite (regulator cutoff : ℚ)
  | iterated (order : LimitOrder)
  | static (system : StaticSystem)
  deriving DecidableEq

inductive Authority where
  | exactEvaluation
  | analyticLimit
  | staticAlgebra
  | empiricalTrend
  deriving DecidableEq

def Mode.authority : Mode → Authority
  | .finite .. => .exactEvaluation
  | .iterated _ => .analyticLimit
  | .static _ => .staticAlgebra

def Mode.InRegime : Mode → Prop
  | .finite regulator cutoff => 0 < regulator ∧ 0 ≤ cutoff
  | .iterated _ | .static _ => True

instance (mode : Mode) : Decidable mode.InRegime := by
  cases mode <;> unfold Mode.InRegime <;> infer_instance

inductive Truncation where
  | notApplicable
  | unknown
  | declaredOrder (order : Nat)
  deriving DecidableEq

inductive Remainder where
  | notApplicable
  | unassessed
  | declaredJointBound (original : SourceIndex)
  deriving DecidableEq

/-- The caller selects the exact normalized model and observable correspondence.
These references identify the scope under which the mathematical proof applies. -/
structure Declaration where
  sourceModel : SourceIndex
  targetModel : SourceIndex
  observableMap : SourceIndex
  regime : SourceIndex
  assumptions : SourceIndex
  mode : Mode
  authority : Authority
  truncation : Truncation
  remainder : Remainder
  deriving DecidableEq

inductive Report where
  | evaluation (value : ℚ)
  | limit (value : ℚ)
  | constraint (value : StaticAnswer)
  deriving DecidableEq

def Mode.report : Mode → Report
  | .finite regulator cutoff => .evaluation (regulated regulator cutoff)
  | .iterated order => .limit order.value
  | .static system => .constraint system.answer

def Report.Sound : Report → Mode → Prop
  | .evaluation value, .finite regulator cutoff =>
    (value : ℝ) = regulated (regulator : ℝ) (cutoff : ℝ)
  | .limit value, .iterated order => order.Holds (value : ℝ)
  | .constraint answer, .static system => answer.Sound system
  | _, _ => False

theorem Mode.report_sound (mode : Mode) : mode.report.Sound mode := by
  cases mode with
  | finite regulator cutoff => exact regulated_cast regulator cutoff
  | iterated order => exact (LimitOrder.exact order _).mpr rfl
  | static system => exact system.answer_sound

structure Packet where
  declaration : Declaration
  report : Report
  deriving DecidableEq

structure Certificate (selected : Declaration) (packet : Packet) : Type where
  exact_scope : packet.declaration = selected
  exact_authority : selected.authority = selected.mode.authority
  in_regime : selected.mode.InRegime
  no_truncation : selected.truncation = .notApplicable
  no_remainder : selected.remainder = .notApplicable
  exact_report : packet.report = selected.mode.report

theorem Certificate.mathematical_result {selected : Declaration} {packet : Packet}
    (certificate : Certificate selected packet) : packet.report.Sound selected.mode := by
  rw [certificate.exact_report]
  exact selected.mode.report_sound

inductive Failure where
  | requestRejected
  | packetRejected
  | scopeMismatch
  | outsideRegime
  | authorityMismatch
  | unsupportedTruncation
  | unsupportedRemainder
  | reportMismatch
  deriving DecidableEq, Repr

def check (selected : Declaration) (packet : Packet) : Except Failure (Certificate selected packet) :=
  if scope : packet.declaration = selected then
    if regime : selected.mode.InRegime then
      if authority : selected.authority = selected.mode.authority then
        if truncation : selected.truncation = .notApplicable then
          if remainder : selected.remainder = .notApplicable then
            if report : packet.report = selected.mode.report then
              .ok ⟨scope, authority, regime, truncation, remainder, report⟩
            else .error .reportMismatch
          else .error .unsupportedRemainder
        else .error .unsupportedTruncation
      else .error .authorityMismatch
    else .error .outsideRegime
  else .error .scopeMismatch

open GeoLean.Wire

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def rational := Fields.rational? 256

private def tagged? : Value → Option Value
  | .object fields => Fields.field? fields "kind"
  | _ => none

private def mode? (value : Value) : Option Mode := do
  match ← tagged? value with
  | .string "finite" =>
    let fields ← Fields.object? ["kind", "regulator", "cutoff"] value
    return .finite (← rational (← Fields.field? fields "regulator"))
      (← rational (← Fields.field? fields "cutoff"))
  | .string "iterated_limit" =>
    let fields ← Fields.object? ["kind", "order"] value
    let order ← match ← Fields.field? fields "order" with
      | .string "regulator_then_cutoff" => some LimitOrder.regulatorThenCutoff
      | .string "cutoff_then_regulator" => some LimitOrder.cutoffThenRegulator
      | _ => none
    return .iterated order
  | .string "static_constraint" =>
    let fields ← Fields.object? ["kind", "total", "difference", "fixed_left"] value
    let fixedLeft ← match ← Fields.field? fields "fixed_left" with
      | .null => some none
      | pinned => some <$> rational pinned
    return .static ⟨← rational (← Fields.field? fields "total"),
      ← rational (← Fields.field? fields "difference"), fixedLeft⟩
  | _ => none

private def authority? : Value → Option Authority
  | .string "exact_evaluation" => some .exactEvaluation
  | .string "analytic_limit" => some .analyticLimit
  | .string "static_algebra" => some .staticAlgebra
  | .string "empirical_trend" => some .empiricalTrend
  | _ => none

private def truncation? : Value → Option Truncation
  | .string "not_applicable" => some .notApplicable
  | .string "unknown" => some .unknown
  | value => do
    let fields ← Fields.object? ["declared_order"] value
    return .declaredOrder (← Fields.natural? 65535 (← Fields.field? fields "declared_order"))

private def remainder? : Value → Option Remainder
  | .string "not_applicable" => some .notApplicable
  | .string "unassessed" => some .unassessed
  | value => do
    let fields ← Fields.object? ["declared_joint_bound"] value
    return .declaredJointBound (← source? (← Fields.field? fields "declared_joint_bound"))

def decodeDeclaration (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["source_model", "target_model", "observable_map", "regime",
    "assumptions", "relation", "authority", "truncation", "correlated_remainder"] value
  return ⟨← source? (← Fields.field? fields "source_model"),
    ← source? (← Fields.field? fields "target_model"),
    ← source? (← Fields.field? fields "observable_map"),
    ← source? (← Fields.field? fields "regime"),
    ← source? (← Fields.field? fields "assumptions"),
    ← mode? (← Fields.field? fields "relation"),
    ← authority? (← Fields.field? fields "authority"),
    ← truncation? (← Fields.field? fields "truncation"),
    ← remainder? (← Fields.field? fields "correlated_remainder")⟩

def decodeReport (value : Value) : Option Report := do
  match ← tagged? value with
  | .string "finite" =>
    let fields ← Fields.object? ["kind", "value"] value
    return .evaluation (← rational (← Fields.field? fields "value"))
  | .string "iterated_limit" =>
    let fields ← Fields.object? ["kind", "value"] value
    return .limit (← rational (← Fields.field? fields "value"))
  | .string "static_solution" =>
    let fields ← Fields.object? ["kind", "left", "right"] value
    return .constraint (.solution (← rational (← Fields.field? fields "left"))
      (← rational (← Fields.field? fields "right")))
  | .string "static_infeasible" =>
    let _ ← Fields.object? ["kind"] value
    return .constraint .infeasible
  | _ => none

def decodeRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-model-relation-request/1" (← Fields.field? fields "format")
  decodeDeclaration (← Fields.field? fields "declaration")

def decodePacket (value : Value) : Option Packet := do
  let fields ← Fields.object? ["format", "declaration", "report"] value
  Fields.literal? "geolean-model-relation-report/1" (← Fields.field? fields "format")
  return ⟨← decodeDeclaration (← Fields.field? fields "declaration"),
    ← decodeReport (← Fields.field? fields "report")⟩

structure OriginalCertificate (requestBytes packetBytes : List UInt8) (limits : Limits) where
  requested : Declaration
  packet : Packet
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some requested
  original_packet : Fields.decodeBytes decodePacket packetBytes limits = some packet
  checked : Certificate requested packet

def replay (requestBytes packetBytes : List UInt8) (limits : Limits) :
    Except Failure (OriginalCertificate requestBytes packetBytes limits) :=
  match originalRequest : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some requested =>
    match originalPacket : Fields.decodeBytes decodePacket packetBytes limits with
    | none => .error .packetRejected
    | some packet =>
      (check requested packet).map (fun checked => ⟨requested, packet, originalRequest, originalPacket, checked⟩)

theorem OriginalCertificate.original_documents {requestBytes packetBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes packetBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.requested) ∧
    (∃ value, Grammar.ByteDocument packetBytes value ∧ Grammar.Admissible limits packetBytes value ∧
      decodePacket value = some certificate.packet) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_packet⟩

theorem OriginalCertificate.mathematical_result {requestBytes packetBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes packetBytes limits) :
    certificate.packet.report.Sound certificate.requested.mode :=
  certificate.checked.mathematical_result

#print axioms regulated_cast
#print axioms remove_regulator_at_fixed_cutoff
#print axioms raise_cutoff_at_fixed_regulator
#print axioms LimitOrder.exact
#print axioms iterated_limits_do_not_commute
#print axioms StaticSystem.exact
#print axioms StaticSystem.answer_sound
#print axioms Mode.report_sound
#print axioms Certificate.mathematical_result
#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.mathematical_result

end GeoLean.Dynamics.ModelRelationLimits
