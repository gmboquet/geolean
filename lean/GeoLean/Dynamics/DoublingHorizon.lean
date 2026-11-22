import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.Iterate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic
import GeoLean.Foundation.Mathlib.MeasureTheory.Measure.Haar.Unique
import GeoLean.General.ScientificTypes
import GeoLean.Scientific.Measures
import GeoLean.Wire.Fields

/-! Distinct exact trajectory, law and finite-window targets on the unit circle. -/
namespace GeoLean.Dynamics.DoublingHorizon

open Function Set MeasureTheory
open GeoLean.General (SourceIndex)

attribute [local instance] Real.fact_zero_lt_one

/-- The normalized doubling map is multiplication by two modulo a unit turn. -/
noncomputable def advance (angle : UnitAddCircle) : UnitAddCircle := (2 : ℕ) • angle

/-- The specified observable is the canonical scalar angle in `[0,1)`. -/
noncomputable def angle (point : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco 1 0 point : ℝ)

theorem angle_real (point : ℝ) : angle (point : UnitAddCircle) = Int.fract point := by
  change (AddCircle.equivIco 1 0 (QuotientAddGroup.mk point) : ℝ) = Int.fract point
  simp

theorem angle_measurable : Measurable angle := by
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem advance_real (point : ℝ) :
    advance (point : UnitAddCircle) = (↑(2 * point) : UnitAddCircle) := by
  simp only [advance, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

def advanceRational (point : ℚ) : ℚ := Int.fract (2 * point)

theorem rational_advance_exact (point : ℚ) :
    ((advanceRational point : ℚ) : ℝ) = angle (advance ((point : ℝ) : UnitAddCircle)) := by
  rw [advance_real, angle_real]
  simp only [advanceRational, Rat.cast_fract, Rat.cast_mul, Rat.cast_ofNat]

theorem rational_advance_circle (point : ℚ) :
    (((advanceRational point : ℚ) : ℝ) : UnitAddCircle) = advance ((point : ℝ) : UnitAddCircle) := by
  rw [rational_advance_exact, advance_real, angle_real, AddCircle.coe_fract]

theorem rational_orbit_circle (initial : ℚ) (step : ℕ) :
    (((advanceRational^[step] initial : ℚ) : ℝ) : UnitAddCircle) =
      advance^[step] ((initial : ℝ) : UnitAddCircle) := by
  induction step with
  | zero => rfl
  | succ step previous =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rational_advance_circle, previous]

theorem rational_orbit_range {initial : ℚ} (admitted : initial ∈ Ico 0 1) (step : ℕ) :
    advanceRational^[step] initial ∈ Ico 0 1 := by
  cases step with
  | zero => exact admitted
  | succ step =>
    rw [Function.iterate_succ_apply']
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem rational_orbit_angle {initial : ℚ} (admitted : initial ∈ Ico 0 1) (step : ℕ) :
    ((advanceRational^[step] initial : ℚ) : ℝ) = angle (advance^[step] ((initial : ℝ) : UnitAddCircle)) := by
  rw [← rational_orbit_circle, angle_real]
  have range := rational_orbit_range admitted step
  exact (Int.fract_eq_self.mpr ⟨by exact_mod_cast range.1, by exact_mod_cast range.2⟩).symm

theorem zero_trajectory (step : ℕ) :
    angle (advance^[step] (0 : UnitAddCircle)) = 0 := by
  have fixed : advance^[step] (0 : UnitAddCircle) = 0 := by
    induction step with
    | zero => rfl
    | succ step previous => simp only [Function.iterate_succ_apply', previous, advance, nsmul_zero]
  rw [fixed]
  rw [← AddCircle.coe_zero, angle_real, Int.fract_zero]

noncomputable def uniform : Measure UnitAddCircle := volume

theorem uniform_total : uniform univ = 1 := UnitAddCircle.measure_univ

theorem uniform_invariant : MeasurePreserving advance uniform uniform := by
  simpa only [uniform, advance, natCast_zsmul] using
    (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) (n := (2 : ℤ)) (by decide))

theorem uniform_angular_mean : (∫ point, angle point ∂uniform) = (1 / 2 : ℝ) := by
  have awayFromEndpoint : ∀ᵐ point : ℝ, point ≠ 1 := by simp [ae_iff, measure_singleton]
  calc
    _ = ∫ point in (0 : ℝ)..1, angle (point : UnitAddCircle) := by
      simpa only [uniform, zero_add] using (UnitAddCircle.intervalIntegral_preimage 0 angle).symm
    _ = ∫ point in (0 : ℝ)..1, point := by
      apply intervalIntegral.integral_congr_ae'
      · filter_upwards [awayFromEndpoint] with point different supported
        rw [angle_real]
        exact Int.fract_eq_self.mpr ⟨supported.1.le, lt_of_le_of_ne supported.2 different⟩
      · filter_upwards with point supported
        exact False.elim (by linarith [supported.1, supported.2])
    _ = 1 / 2 := by rw [integral_id]; norm_num

theorem uniform_mean_after_iterate (step : ℕ) :
    (∫ point, angle (advance^[step] point) ∂uniform) = (1 / 2 : ℝ) := by
  have preserved := uniform_invariant.iterate step
  have mean := integral_map (μ := uniform) preserved.measurable.aemeasurable
    angle_measurable.aestronglyMeasurable
  rw [preserved.map_eq, uniform_angular_mean] at mean
  exact mean.symm

/-- A window includes exactly `count` consecutive discrete steps starting at `first`. -/
structure Window where
  first : ℕ
  count : ℕ
  deriving DecidableEq

def Window.history (window : Window) (initial : ℚ) : List ℚ :=
  List.iterate advanceRational (advanceRational^[window.first] initial) window.count

@[simp] theorem Window.history_length (window : Window) (initial : ℚ) :
    (window.history initial).length = window.count := by
  simp [Window.history]

theorem Window.history_angle (window : Window) {initial : ℚ} (admitted : initial ∈ Ico 0 1)
    {offset : ℕ} (within : offset < (window.history initial).length) :
    ((window.history initial)[offset] : ℝ) =
      angle (advance^[window.first + offset] ((initial : ℝ) : UnitAddCircle)) := by
  change ((List.iterate advanceRational (advanceRational^[window.first] initial) window.count)[offset] : ℝ) = _
  rw [List.getElem_iterate, ← Function.iterate_add_apply, Nat.add_comm offset]
  exact rational_orbit_angle admitted _

/-- The first qualifying offset from the exact opening of the selected window. -/
def Window.firstCrossing (window : Window) (initial threshold : ℚ) : Option ℕ :=
  (window.history initial).findIdx? (fun value => decide (threshold ≤ value))

def Window.CrossingSound (window : Window) (initial threshold : ℚ) : Option ℕ → Prop
  | some offset => offset < window.count ∧
    (threshold : ℝ) ≤ angle (advance^[window.first + offset] ((initial : ℝ) : UnitAddCircle)) ∧
    ∀ earlier < offset, angle (advance^[window.first + earlier] ((initial : ℝ) : UnitAddCircle)) <
      (threshold : ℝ)
  | none => ∀ offset < window.count, angle (advance^[window.first + offset] ((initial : ℝ) : UnitAddCircle)) <
    (threshold : ℝ)

theorem Window.firstCrossing_sound (window : Window) {initial : ℚ} (admitted : initial ∈ Ico 0 1)
    (threshold : ℚ) : window.CrossingSound initial threshold (window.firstCrossing initial threshold) := by
  unfold Window.firstCrossing
  cases found : (window.history initial).findIdx? (fun value => decide (threshold ≤ value)) with
  | some offset =>
    simp only [Window.CrossingSound]
    obtain ⟨present, above, earlierBelow⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    refine ⟨by simpa using present, ?_, ?_⟩
    · rw [← window.history_angle admitted present]
      exact_mod_cast (of_decide_eq_true above)
    · intro earlier before
      rw [← window.history_angle admitted (before.trans present)]
      have below := earlierBelow earlier before
      exact_mod_cast (lt_of_not_ge (fun ge => below (decide_eq_true ge)))
  | none =>
    simp only [Window.CrossingSound]
    intro offset inside
    have present : offset < (window.history initial).length := by simpa using inside
    rw [← window.history_angle admitted present]
    have missing := List.findIdx?_eq_none_iff.mp found _ (List.getElem_mem present)
    exact_mod_cast (lt_of_not_ge (fun ge => Bool.false_ne_true (missing.symm.trans (decide_eq_true ge))))

inductive Target where
  | sameInitial (initial : ℚ)
  | uniformMean
  | finiteHistory (initial : ℚ) (window : Window)
  | firstCrossing (initial threshold : ℚ) (window : Window)
  deriving DecidableEq

inductive Authority where
  | exactOrbit
  | invariantProbability
  | exactHistory
  | exactCrossing
  | nearbyShadowing
  | stabilityTrend
  deriving DecidableEq

def Target.authority : Target → Authority
  | .sameInitial _ => .exactOrbit
  | .uniformMean => .invariantProbability
  | .finiteHistory .. => .exactHistory
  | .firstCrossing .. => .exactCrossing

inductive Transient where
  | retainFromInitial
  | dropBefore (step : ℕ)
  | notApplicable
  deriving DecidableEq

def Window.transient (window : Window) : Transient :=
  if window.first = 0 then .retainFromInitial else .dropBefore window.first

def Target.transient : Target → Transient
  | .sameInitial _ => .retainFromInitial
  | .uniformMean => .notApplicable
  | .finiteHistory _ window | .firstCrossing _ _ window => window.transient

inductive LawStatus where
  | noStationarityAssumed
  | uniformInvariant
  | mixingRateClaimed
  deriving DecidableEq

def Target.lawStatus : Target → LawStatus
  | .uniformMean => .uniformInvariant
  | _ => .noStationarityAssumed

inductive Metric where
  | exactAngle
  | absoluteError
  deriving DecidableEq

def Target.Admissible (target : Target) (maximumSteps : ℕ) : Prop :=
  match target with
  | .sameInitial initial => initial = 0
  | .uniformMean => True
  | .finiteHistory initial window =>
    initial ∈ Ico 0 1 ∧ 0 < window.count ∧ window.first + window.count ≤ maximumSteps
  | .firstCrossing initial threshold window =>
    initial ∈ Ico 0 1 ∧ threshold ∈ Icc 0 1 ∧ 0 < window.count ∧ window.first + window.count ≤ maximumSteps

instance (target : Target) (maximumSteps : ℕ) : Decidable (target.Admissible maximumSteps) := by
  cases target <;> simp only [Target.Admissible, mem_Ico, mem_Icc] <;> infer_instance

structure Declaration where
  model : SourceIndex
  observable : SourceIndex
  initialOrLaw : SourceIndex
  assumptions : SourceIndex
  target : Target
  metric : Metric
  transient : Transient
  lawStatus : LawStatus
  authority : Authority
  deriving DecidableEq

inductive Report where
  | constantOrbit (value : ℚ)
  | angularMean (value : ℚ)
  | history (values : List ℚ)
  | firstHit (offset : Option ℕ)
  deriving DecidableEq

def Target.report : Target → Report
  | .sameInitial _ => .constantOrbit 0
  | .uniformMean => .angularMean (1 / 2)
  | .finiteHistory initial window => .history (window.history initial)
  | .firstCrossing initial threshold window => .firstHit (window.firstCrossing initial threshold)

def Report.Sound : Report → Target → Prop
  | .constantOrbit value, .sameInitial initial =>
    ∀ step : ℕ, angle (advance^[step] ((initial : ℝ) : UnitAddCircle)) = (value : ℝ)
  | .angularMean value, .uniformMean =>
    uniform univ = 1 ∧ MeasurePreserving advance uniform uniform ∧
      (∫ point, angle point ∂uniform) = (value : ℝ)
  | .history values, .finiteHistory initial window =>
    values.length = window.count ∧ ∀ offset (inside : offset < values.length),
      (values[offset] : ℝ) = angle (advance^[window.first + offset] ((initial : ℝ) : UnitAddCircle))
  | .firstHit offset, .firstCrossing initial threshold window => window.CrossingSound initial threshold offset
  | _, _ => False

theorem Target.report_sound {target : Target} {maximumSteps : ℕ} (admitted : target.Admissible maximumSteps) :
    target.report.Sound target := by
  cases target with
  | sameInitial initial =>
    have zero : initial = 0 := admitted
    subst initial
    intro step
    simpa only [Rat.cast_zero, AddCircle.coe_zero] using zero_trajectory step
  | uniformMean =>
    exact ⟨uniform_total, uniform_invariant, by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using uniform_angular_mean⟩
  | finiteHistory initial window =>
    exact ⟨window.history_length initial, fun _ inside => window.history_angle admitted.1 inside⟩
  | firstCrossing initial threshold window =>
    exact window.firstCrossing_sound admitted.1 threshold

structure Packet where
  declaration : Declaration
  report : Report
  deriving DecidableEq

structure Certificate (selected : Declaration) (packet : Packet) (maximumSteps : ℕ) : Type where
  exact_scope : packet.declaration = selected
  admitted : selected.target.Admissible maximumSteps
  exact_metric : selected.metric = .exactAngle
  exact_transient : selected.transient = selected.target.transient
  exact_law : selected.lawStatus = selected.target.lawStatus
  exact_authority : selected.authority = selected.target.authority
  exact_report : packet.report = selected.target.report

theorem Certificate.mathematical_result {selected : Declaration} {packet : Packet} {maximumSteps : ℕ}
    (certificate : Certificate selected packet maximumSteps) : packet.report.Sound selected.target := by
  rw [certificate.exact_report]
  exact Target.report_sound certificate.admitted

inductive Failure where
  | requestRejected
  | packetRejected
  | scopeMismatch
  | inadmissibleTarget
  | metricMismatch
  | transientMismatch
  | lawMismatch
  | authorityMismatch
  | reportMismatch
  deriving DecidableEq, Repr

def check (selected : Declaration) (packet : Packet) (maximumSteps : ℕ) :
    Except Failure (Certificate selected packet maximumSteps) :=
  if scope : packet.declaration = selected then
    if admitted : selected.target.Admissible maximumSteps then
      if metric : selected.metric = .exactAngle then
        if transient : selected.transient = selected.target.transient then
          if law : selected.lawStatus = selected.target.lawStatus then
            if authority : selected.authority = selected.target.authority then
              if report : packet.report = selected.target.report then
                .ok ⟨scope, admitted, metric, transient, law, authority, report⟩
              else .error .reportMismatch
            else .error .authorityMismatch
          else .error .lawMismatch
        else .error .transientMismatch
      else .error .metricMismatch
    else .error .inadmissibleTarget
  else .error .scopeMismatch

open GeoLean.Wire

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private def rational := Fields.rational? 256
private def step? := Fields.natural? 65535

private def tagged? : Value → Option Value
  | .object fields => Fields.field? fields "kind"
  | _ => none

private def window? (value : Value) : Option Window := do
  let fields ← Fields.object? ["first", "count"] value
  return ⟨← step? (← Fields.field? fields "first"), ← step? (← Fields.field? fields "count")⟩

private def target? (value : Value) : Option Target := do
  match ← tagged? value with
  | .string "same_initial" =>
    let fields ← Fields.object? ["kind", "initial"] value
    return .sameInitial (← rational (← Fields.field? fields "initial"))
  | .string "uniform_mean" =>
    let _ ← Fields.object? ["kind"] value
    return .uniformMean
  | .string "finite_history" =>
    let fields ← Fields.object? ["kind", "initial", "window"] value
    return .finiteHistory (← rational (← Fields.field? fields "initial"))
      (← window? (← Fields.field? fields "window"))
  | .string "first_crossing" =>
    let fields ← Fields.object? ["kind", "initial", "threshold", "window"] value
    return .firstCrossing (← rational (← Fields.field? fields "initial"))
      (← rational (← Fields.field? fields "threshold")) (← window? (← Fields.field? fields "window"))
  | _ => none

private def metric? : Value → Option Metric
  | .string "exact_angle" => some .exactAngle
  | .string "absolute_error" => some .absoluteError
  | _ => none

private def transient? : Value → Option Transient
  | .string "retain_from_initial" => some .retainFromInitial
  | .string "not_applicable" => some .notApplicable
  | value => do
    let fields ← Fields.object? ["drop_before"] value
    return .dropBefore (← step? (← Fields.field? fields "drop_before"))

private def law? : Value → Option LawStatus
  | .string "no_stationarity_assumed" => some .noStationarityAssumed
  | .string "uniform_invariant" => some .uniformInvariant
  | .string "mixing_rate_claimed" => some .mixingRateClaimed
  | _ => none

private def authority? : Value → Option Authority
  | .string "exact_orbit" => some .exactOrbit
  | .string "invariant_probability" => some .invariantProbability
  | .string "exact_history" => some .exactHistory
  | .string "exact_crossing" => some .exactCrossing
  | .string "nearby_shadowing" => some .nearbyShadowing
  | .string "stability_trend" => some .stabilityTrend
  | _ => none

def decodeDeclaration (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["model", "observable", "initial_or_law", "assumptions",
    "target", "metric", "transient", "law_status", "authority"] value
  return ⟨← source? (← Fields.field? fields "model"), ← source? (← Fields.field? fields "observable"),
    ← source? (← Fields.field? fields "initial_or_law"), ← source? (← Fields.field? fields "assumptions"),
    ← target? (← Fields.field? fields "target"), ← metric? (← Fields.field? fields "metric"),
    ← transient? (← Fields.field? fields "transient"), ← law? (← Fields.field? fields "law_status"),
    ← authority? (← Fields.field? fields "authority")⟩

def decodeReport (value : Value) : Option Report := do
  match ← tagged? value with
  | .string "constant_orbit" =>
    let fields ← Fields.object? ["kind", "value"] value
    return .constantOrbit (← rational (← Fields.field? fields "value"))
  | .string "angular_mean" =>
    let fields ← Fields.object? ["kind", "value"] value
    return .angularMean (← rational (← Fields.field? fields "value"))
  | .string "history" =>
    let fields ← Fields.object? ["kind", "values"] value
    return .history (← Fields.array? rational (← Fields.field? fields "values"))
  | .string "first_hit" =>
    let fields ← Fields.object? ["kind", "offset"] value
    let offset ← match ← Fields.field? fields "offset" with
      | .null => some none
      | number => some <$> step? number
    return .firstHit offset
  | _ => none

def decodeRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "declaration"] value
  Fields.literal? "geolean-long-horizon-request/1" (← Fields.field? fields "format")
  decodeDeclaration (← Fields.field? fields "declaration")

def decodePacket (value : Value) : Option Packet := do
  let fields ← Fields.object? ["format", "declaration", "report"] value
  Fields.literal? "geolean-long-horizon-report/1" (← Fields.field? fields "format")
  return ⟨← decodeDeclaration (← Fields.field? fields "declaration"),
    ← decodeReport (← Fields.field? fields "report")⟩

structure OriginalCertificate (requestBytes packetBytes : List UInt8)
    (limits : Limits) (maximumSteps : ℕ) where
  requested : Declaration
  packet : Packet
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some requested
  original_packet : Fields.decodeBytes decodePacket packetBytes limits = some packet
  checked : Certificate requested packet maximumSteps

def replay (requestBytes packetBytes : List UInt8) (limits : Limits) (maximumSteps : ℕ) :
    Except Failure (OriginalCertificate requestBytes packetBytes limits maximumSteps) :=
  match originalRequest : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some requested =>
    match originalPacket : Fields.decodeBytes decodePacket packetBytes limits with
    | none => .error .packetRejected
    | some packet =>
      (check requested packet maximumSteps).map
        (fun checked => ⟨requested, packet, originalRequest, originalPacket, checked⟩)

theorem OriginalCertificate.original_documents {requestBytes packetBytes : List UInt8} {limits : Limits}
    {maximumSteps : ℕ} (certificate : OriginalCertificate requestBytes packetBytes limits maximumSteps) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.requested) ∧
    (∃ value, Grammar.ByteDocument packetBytes value ∧ Grammar.Admissible limits packetBytes value ∧
      decodePacket value = some certificate.packet) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_packet⟩

theorem OriginalCertificate.mathematical_result {requestBytes packetBytes : List UInt8} {limits : Limits}
    {maximumSteps : ℕ} (certificate : OriginalCertificate requestBytes packetBytes limits maximumSteps) :
    certificate.packet.report.Sound certificate.requested.target :=
  certificate.checked.mathematical_result

#print axioms angle_real
#print axioms angle_measurable
#print axioms rational_advance_exact
#print axioms rational_orbit_angle
#print axioms zero_trajectory
#print axioms uniform_total
#print axioms uniform_invariant
#print axioms uniform_angular_mean
#print axioms uniform_mean_after_iterate
#print axioms Window.history_angle
#print axioms Window.firstCrossing_sound
#print axioms Target.report_sound
#print axioms Certificate.mathematical_result
#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.mathematical_result

end GeoLean.Dynamics.DoublingHorizon
