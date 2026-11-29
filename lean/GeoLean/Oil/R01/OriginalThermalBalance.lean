import GeoLean.Scientific.Measures
import GeoLean.Wire.Fields
import Mathlib.Data.List.Forall2

/-! Conditional interval accounting for the exact registered Oil R01 wire.
The adopter supplies the physical meaning and calibration of the stocks and
transfers. This replay recomputes the component and energy channels separately. -/
namespace GeoLean.Oil.R01.OriginalThermalBalance

open GeoLean.Wire

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Band.Contains (band : Band) (value : ℚ) : Prop :=
  band.lower ≤ value ∧ value ≤ band.upper

def sumBands (bands : List Band) : Band :=
  ⟨(bands.map Band.lower).sum, (bands.map Band.upper).sum⟩

def residual (closing outward opening : List Band) : Band :=
  let final := sumBands (closing ++ outward)
  let initial := sumBands opening
  ⟨final.lower - initial.upper, final.upper - initial.lower⟩

theorem sum_encloses {bands : List Band} {readings : List ℚ}
    (bounds : List.Forall₂ Band.Contains bands readings) :
    (sumBands bands).Contains readings.sum := by
  induction bounds with
  | nil => simp [sumBands, Band.Contains]
  | @cons band value rest values current _ ih =>
    exact ⟨add_le_add current.1 ih.1, add_le_add current.2 ih.2⟩

/-- Negative measured transfers are allowed because the adopted direction is
outward positive. Each premise refers to the same registered channel. -/
theorem residual_encloses {closing outward opening : List Band} {last flux first : List ℚ}
    (atClose : List.Forall₂ Band.Contains closing last)
    (inTransit : List.Forall₂ Band.Contains outward flux)
    (atOpen : List.Forall₂ Band.Contains opening first) :
    (residual closing outward opening).Contains ((last ++ flux).sum - first.sum) := by
  have final := sum_encloses (List.rel_append atClose inTransit)
  have initial := sum_encloses atOpen
  exact ⟨sub_le_sub final.1 initial.2, sub_le_sub final.2 initial.1⟩

def absoluteUpper (band : Band) : ℚ := max |band.lower| |band.upper|

theorem absolute_upper_sound {value : ℚ} {band : Band} (inside : band.Contains value) :
    |value| ≤ absoluteUpper band := by
  apply abs_le.mpr
  have lo : -absoluteUpper band ≤ band.lower := by
    exact (neg_le_neg (le_max_left |band.lower| |band.upper|)).trans (neg_abs_le _)
  have hi : band.upper ≤ absoluteUpper band :=
    (le_abs_self _).trans (le_max_right |band.lower| |band.upper|)
  exact ⟨lo.trans inside.1, inside.2.trans hi⟩

inductive Decision where
  | withinTolerance | outsideTolerance | unresolved
  deriving DecidableEq, Repr

def classify (band : Band) (tolerance : ℚ) : Decision :=
  if -tolerance ≤ band.lower ∧ band.lower ≤ band.upper ∧ band.upper ≤ tolerance then .withinTolerance
  else if band.upper < -tolerance ∨ tolerance < band.lower then .outsideTolerance
  else .unresolved

theorem within_tolerance_sound {band : Band} {tolerance value : ℚ}
    (passed : classify band tolerance = .withinTolerance) (inside : band.Contains value) :
    |value| ≤ tolerance := by
  unfold classify at passed
  split at passed
  · rename_i thresholds
    exact abs_le.mpr ⟨thresholds.1.trans inside.1, inside.2.trans thresholds.2.2⟩
  · split at passed <;> contradiction

def combined (decisions : List Decision) : Decision :=
  if decisions.contains .outsideTolerance then .outsideTolerance
  else if decisions.all (· == .withinTolerance) then .withinTolerance
  else .unresolved

structure Channel where
  closing : List Band
  outward : List Band
  opening : List Band
  tolerance : ℚ
  deriving DecidableEq, Repr

structure ChannelReport where
  residual : Band
  tolerance : ℚ
  absoluteResidualUpper : ℚ
  decision : Decision
  deriving DecidableEq, Repr

def Channel.report (channel : Channel) : ChannelReport :=
  let band := residual channel.closing channel.outward channel.opening
  ⟨band, channel.tolerance, absoluteUpper band, classify band channel.tolerance⟩

structure Balance where
  componentMassKg : List (String × Channel)
  totalEnergyJ : Channel
  deriving DecidableEq, Repr

structure Report where
  componentMassKg : List (String × ChannelReport)
  totalEnergyJ : ChannelReport
  decision : Decision
  deriving DecidableEq, Repr

def Balance.report (balance : Balance) : Report :=
  let mass := balance.componentMassKg.map (fun (name, channel) => (name, channel.report))
  let energy := balance.totalEnergyJ.report
  ⟨mass, energy, combined (energy.decision :: mass.map (·.2.decision))⟩

structure Support where
  compartment : String
  geometry : String
  frame : String
  epoch : String
  energyReference : String
  startSeconds : ℚ
  endSeconds : ℚ
  deriving DecidableEq, Repr

inductive LaneKind where
  | wellEnthalpy | faceEnthalpy | boundaryHeat
  deriving DecidableEq, Repr

structure Lane where
  name : String
  kind : LaneKind
  supportId : String
  deriving DecidableEq, Repr

structure Originals where
  registrationSha256 : String
  modelSha256 : String
  wellControlsSha256 : String
  traceSha256 : String
  deriving DecidableEq, Repr

structure Registration where
  support : Support
  phases : List String
  components : List (String × ℚ)
  lanes : List Lane
  energyTolerance : ℚ
  modelSha256 : String
  wellControlsSha256 : String
  traceSha256 : String
  deriving DecidableEq, Repr

private def identifier? : Value → Option String
  | .string text => do
    let head :: tail := text.toList | none
    let alnum := fun c : Char => c.isAlpha || c.isDigit
    guard (alnum head && tail.length < 128 && tail.all (fun c => alnum c || ['_', '.', ':', '/', '-'].contains c))
    pure text
  | _ => none

private def digest? : Value → Option String
  | .string text => do
    guard (GeoLean.Scientific.Measures.digestSyntax text)
    pure text
  | _ => none

private def band? (nonnegative : Bool) (bits : Nat) : Value → Option Band
  | .array [lo, hi] => do
    let lower ← Fields.rational? bits lo
    let upper ← Fields.rational? bits hi
    guard (lower ≤ upper ∧ (nonnegative = true → 0 ≤ lower))
    pure ⟨lower, upper⟩
  | _ => none

private def support? (row : List (String × Value)) : Option Support := do
  let scope ← Fields.object? ["compartment_id", "geometry_id", "frame", "time_epoch", "energy_reference_id"]
    (← Fields.field? row "scope")
  let compartment ← identifier? (← Fields.field? scope "compartment_id")
  let geometry ← identifier? (← Fields.field? scope "geometry_id")
  let frame ← identifier? (← Fields.field? scope "frame")
  let epoch ← identifier? (← Fields.field? scope "time_epoch")
  let energy ← identifier? (← Fields.field? scope "energy_reference_id")
  Fields.literal? "OUTWARD_POSITIVE_INTERVAL_INTEGRALS" (← Fields.field? row "transfer_convention")
  let window ← band? false 256 (← Fields.field? row "window_s")
  guard (window.lower < window.upper)
  pure ⟨compartment, geometry, frame, epoch, energy, window.lower, window.upper⟩

private def roster? (value : Value) : Option (List String) := do
  let names ← Fields.array? identifier? value
  guard (2 ≤ names.length ∧ names.length ≤ 12 ∧ names.Nodup)
  pure names

private def lane? (entry : String × Value) : Option Lane := do
  let name ← identifier? (.string entry.1)
  let row ← Fields.object? ["kind", "support_id"] entry.2
  let kind ← match ← Fields.field? row "kind" with
    | .string "well_enthalpy" => some LaneKind.wellEnthalpy
    | .string "face_enthalpy" => some LaneKind.faceEnthalpy
    | .string "boundary_heat" => some LaneKind.boundaryHeat
    | _ => none
  let supportId ← identifier? (← Fields.field? row "support_id")
  pure ⟨name, kind, supportId⟩

private def nonnegativeQ (raw : Value) : Option ℚ := do
  let q ← Fields.rational? 256 raw
  guard (0 ≤ q)
  pure q

def decodeRegistration (value : Value) : Option Registration := do
  let row ← Fields.object? ["format", "scope", "window_s", "transfer_convention", "phase_ids", "component_ids",
    "lanes", "component_tolerances_kg", "energy_tolerance_j", "model_sha256", "well_controls_sha256",
    "trace_sha256"] value
  Fields.literal? "scicert-oil-r01-compositional-thermal-registration/1" (← Fields.field? row "format")
  let support ← support? row
  let phases ← roster? (← Fields.field? row "phase_ids")
  let names ← roster? (← Fields.field? row "component_ids")
  let tolerances ← Fields.object? names (← Fields.field? row "component_tolerances_kg")
  let components ← names.mapM fun name => do
    pure (name, ← nonnegativeQ (← Fields.field? tolerances name))
  let .object laneRows ← Fields.field? row "lanes" | none
  let lanes ← laneRows.mapM lane?
  guard (1 ≤ lanes.length ∧ lanes.length ≤ 32 ∧ (lanes.map (·.name)).Nodup ∧
    (lanes.map (fun lane => (lane.kind, lane.supportId))).Nodup)
  guard (lanes.any fun lane => lane.kind == .wellEnthalpy)
  let energy ← nonnegativeQ (← Fields.field? row "energy_tolerance_j")
  let model ← digest? (← Fields.field? row "model_sha256")
  let controls ← digest? (← Fields.field? row "well_controls_sha256")
  let trace ← digest? (← Fields.field? row "trace_sha256")
  pure ⟨support, phases, components, lanes, energy, model, controls, trace⟩

private abbrev PhaseRows := List (List (String × Band))

private def phaseRows? (reg : Registration) (nonnegative : Bool) (value : Value) : Option PhaseRows := do
  let fields ← Fields.object? reg.phases value
  reg.phases.mapM fun phase => do
    let row ← Fields.object? (reg.components.map Prod.fst) (← Fields.field? fields phase)
    reg.components.mapM fun (name, _) => do
      pure (name, ← band? nonnegative 256 (← Fields.field? row name))

private def stock? (reg : Registration) (value : Value) : Option (PhaseRows × List Band) := do
  let row ← Fields.object? ["phase_components_kg", "rock_internal_energy_j", "fluid_internal_energy_j"] value
  let masses ← phaseRows? reg true (← Fields.field? row "phase_components_kg")
  let rock ← band? false 256 (← Fields.field? row "rock_internal_energy_j")
  let fluid ← band? false 256 (← Fields.field? row "fluid_internal_energy_j")
  pure (masses, [rock, fluid])

private def transfer? (reg : Registration) (lane : Lane) (value : Value) : Option (PhaseRows × Band) := do
  let keys := if lane.kind == .boundaryHeat then ["outward_energy_j"]
    else ["outward_phase_components_kg", "outward_energy_j"]
  let row ← Fields.object? keys value
  let energy ← band? false 256 (← Fields.field? row "outward_energy_j")
  let mass ← if lane.kind == .boundaryHeat then some []
    else phaseRows? reg false (← Fields.field? row "outward_phase_components_kg")
  pure (mass, energy)

def decodeTrace (reg : Registration) (value : Value) : Option Balance := do
  let row ← Fields.object? ["format", "scope", "window_s", "transfer_convention", "opening", "closing",
    "lane_transfers"] value
  Fields.literal? "scicert-oil-r01-compositional-thermal-trace/1" (← Fields.field? row "format")
  guard ((← support? row) = reg.support)
  let (openingMass, openingEnergy) ← stock? reg (← Fields.field? row "opening")
  let (closingMass, closingEnergy) ← stock? reg (← Fields.field? row "closing")
  let transfers ← Fields.object? (reg.lanes.map (·.name)) (← Fields.field? row "lane_transfers")
  let exchanges ← reg.lanes.mapM fun lane => do
    transfer? reg lane (← Fields.field? transfers lane.name)
  let outwardMass := exchanges.flatMap Prod.fst
  let components ← reg.components.mapM fun (name, tolerance) => do
    let closing ← closingMass.mapM (·.lookup name)
    let outward ← outwardMass.mapM (·.lookup name)
    let opening ← openingMass.mapM (·.lookup name)
    pure (name, (⟨closing, outward, opening, tolerance⟩ : Channel))
  pure ⟨components, ⟨closingEnergy, exchanges.map Prod.snd, openingEnergy, reg.energyTolerance⟩⟩

def OriginalBinding (selected : Originals) (registration : Registration) : Prop :=
  (selected.modelSha256, selected.wellControlsSha256, selected.traceSha256) =
    (registration.modelSha256, registration.wellControlsSha256, registration.traceSha256) ∧
  [selected.registrationSha256, selected.modelSha256, selected.wellControlsSha256, selected.traceSha256].Nodup ∧
  GeoLean.Scientific.Measures.digestSyntax selected.registrationSha256 = true

instance (selected : Originals) (registration : Registration) :
    Decidable (OriginalBinding selected registration) := by
  unfold OriginalBinding
  infer_instance

structure Checked (registrationBytes traceBytes : List UInt8) (limits : Limits) (selected : Originals) where
  registration : Registration
  balance : Balance
  bound : OriginalBinding selected registration
  registrationExact : Fields.decodeBytes decodeRegistration registrationBytes limits = some registration
  traceExact : Fields.decodeBytes (decodeTrace registration) traceBytes limits = some balance

def replay (registrationBytes traceBytes : List UInt8) (limits : Limits) (selected : Originals) :
    Option (Checked registrationBytes traceBytes limits selected) :=
  match registrationExact : Fields.decodeBytes decodeRegistration registrationBytes limits with
  | none => none
  | some registration =>
    if bound : OriginalBinding selected registration then
      match traceExact : Fields.decodeBytes (decodeTrace registration) traceBytes limits with
      | none => none
      | some balance => some ⟨registration, balance, bound, registrationExact, traceExact⟩
    else none

theorem replay_eq_some {registrationBytes traceBytes limits selected}
    (checked : Checked registrationBytes traceBytes limits selected) :
    replay registrationBytes traceBytes limits selected = some checked := by
  obtain ⟨reg, balance, bound, registrationExact, traceExact⟩ := checked
  unfold replay
  split
  · rename_i absent
    rw [registrationExact] at absent
    contradiction
  · rename_i decoded present
    have same := Option.some.inj (present.symm.trans registrationExact)
    subst decoded
    simp only [dif_pos bound]
    split
    · rename_i absent
      rw [traceExact] at absent
      contradiction
    · rename_i decoded present
      have same := Option.some.inj (present.symm.trans traceExact)
      subst decoded
      rfl

/-- Host custody measures the selected digests and supplies the original
buffers. The kernel decodes those buffers and binds their conditional result. -/
theorem Checked.original_projection {registrationBytes traceBytes limits selected}
    (checked : Checked registrationBytes traceBytes limits selected) :
    OriginalBinding selected checked.registration ∧
    (∃ value, Grammar.ByteDocument registrationBytes value ∧ Grammar.Admissible limits registrationBytes value ∧
      decodeRegistration value = some checked.registration) ∧
    (∃ value, Grammar.ByteDocument traceBytes value ∧ Grammar.Admissible limits traceBytes value ∧
      decodeTrace checked.registration value = some checked.balance) := by
  exact ⟨checked.bound, Fields.decodeBytes_sound checked.registrationExact,
    Fields.decodeBytes_sound checked.traceExact⟩

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .withinTolerance
  | .string "OUTSIDE_TOLERANCE" => some .outsideTolerance
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def channelReport? (unit : String) (value : Value) : Option ChannelReport := do
  let row ← Fields.object? ["unit", "residual", "tolerance", "absolute_residual_upper", "decision"] value
  Fields.literal? unit (← Fields.field? row "unit")
  let residual ← band? false 32768 (← Fields.field? row "residual")
  let tolerance ← nonnegativeQ (← Fields.field? row "tolerance")
  let upper ← Fields.rational? 32768 (← Fields.field? row "absolute_residual_upper")
  let decision ← decision? (← Fields.field? row "decision")
  pure ⟨residual, tolerance, upper, decision⟩

/-- Reopen the exact host report and its original digest, support and unit roles. -/
def decodeReport (reg : Registration) (selected : Originals) (value : Value) : Option Report := do
  let row ← Fields.object? ["format", "registration_sha256", "originals", "scope", "window_s",
    "transfer_convention", "component_mass", "total_energy", "decision", "native_kernel_checked",
    "physical_qualification_established"] value
  Fields.literal? "scicert-oil-r01-compositional-thermal-balance/1" (← Fields.field? row "format")
  Fields.literal? selected.registrationSha256 (← Fields.field? row "registration_sha256")
  let originals ← Fields.object? ["model", "well_controls", "trace"] (← Fields.field? row "originals")
  Fields.literal? selected.modelSha256 (← Fields.field? originals "model")
  Fields.literal? selected.wellControlsSha256 (← Fields.field? originals "well_controls")
  Fields.literal? selected.traceSha256 (← Fields.field? originals "trace")
  guard ((← support? row) = reg.support)
  let .bool false ← Fields.field? row "native_kernel_checked" | none
  let .bool false ← Fields.field? row "physical_qualification_established" | none
  let names := reg.components.map Prod.fst
  let components ← Fields.object? names (← Fields.field? row "component_mass")
  let mass ← names.mapM fun name => do
    pure (name, ← channelReport? "kg" (← Fields.field? components name))
  let energy ← channelReport? "J" (← Fields.field? row "total_energy")
  let decision ← decision? (← Fields.field? row "decision")
  pure ⟨mass, energy, decision⟩

def matchesReport (registrationBytes traceBytes reportBytes : List UInt8) (limits : Limits)
    (selected : Originals) : Bool :=
  match replay registrationBytes traceBytes limits selected with
  | some checked => decide (Fields.decodeBytes (decodeReport checked.registration selected) reportBytes limits =
      some checked.balance.report)
  | none => false

theorem matches_report_of_checked {registrationBytes traceBytes reportBytes limits selected}
    (checked : Checked registrationBytes traceBytes limits selected)
    (same : Fields.decodeBytes (decodeReport checked.registration selected) reportBytes limits =
      some checked.balance.report) :
    matchesReport registrationBytes traceBytes reportBytes limits selected = true := by
  simp only [matchesReport, replay_eq_some checked, same, decide_true]

theorem matches_report_sound {registrationBytes traceBytes reportBytes limits selected}
    (acceptedReport : matchesReport registrationBytes traceBytes reportBytes limits selected = true) :
    ∃ checked : Checked registrationBytes traceBytes limits selected,
      replay registrationBytes traceBytes limits selected = some checked ∧
      ∃ report, Grammar.ByteDocument reportBytes report ∧ Grammar.Admissible limits reportBytes report ∧
        decodeReport checked.registration selected report = some checked.balance.report := by
  unfold matchesReport at acceptedReport
  split at acceptedReport
  · rename_i checked accepted
    exact ⟨checked, accepted, Fields.decodeBytes_sound (of_decide_eq_true acceptedReport)⟩
  · contradiction

#print axioms residual_encloses
#print axioms absolute_upper_sound
#print axioms within_tolerance_sound
#print axioms Checked.original_projection
#print axioms matches_report_sound

end GeoLean.Oil.R01.OriginalThermalBalance
