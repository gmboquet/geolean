import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.LinearCombination

/-! First-checkpoint trap conservation for the registered stagewise charge law.
The host authenticates original digests and supplies same-history generation
support. Escape affects opening stock before the new capture and capacity step. -/
namespace GeoLean.ReservoirFormation.R04.CarryOverLoss

open GeoLean.Wire GeoLean.Wire.Fields

abbrev Band := ℚ × ℚ

private def Band.nonnegative (a : Band) : Prop := 0 ≤ a.1 ∧ a.1 ≤ a.2

private def Band.fraction (a : Band) : Prop := a.nonnegative ∧ a.2 ≤ 1

def Band.contains (band : Band) (point : ℚ) : Prop := band.1 ≤ point ∧ point ≤ band.2

private def Band.product (a b : Band) : Band := (a.1 * b.1, a.2 * b.2)

private def Band.complement (a : Band) : Band := (1 - a.2, 1 - a.1)

/-- One point on a fixed history follows the original order of carry-over,
delivery, and the cap/spill split. -/
theorem stageMass_closes (previous generated expel survive capture carry capacity : ℚ) :
    let expelled := generated * expel
    let delivered := expelled * survive
    let available := previous * carry + delivered * capture
    previous + generated =
      min available capacity + (generated * (1 - expel) + expelled * (1 - survive) +
        delivered * (1 - capture) + previous * (1 - carry) + max 0 (available - capacity)) := by
  let available := previous * carry + generated * expel * survive * capture
  have split : min available capacity + max 0 (available - capacity) = available := by
    by_cases below : available ≤ capacity
    · simp [min_eq_left below, max_eq_left (sub_nonpos.mpr below)]
    · have above : capacity ≤ available := (le_of_not_ge below)
      rw [min_eq_right above, max_eq_right (sub_nonneg.mpr above)]
      ring
  dsimp [available] at split ⊢
  linear_combination -split

structure Inputs where
  previous : Band
  generated : Band
  expelledFraction : Band
  migrationSurvival : Band
  trapCapture : Band
  carryOverRetention : Band
  capacity : Band
  deriving DecidableEq

def Inputs.Valid (input : Inputs) : Prop :=
  input.previous.nonnegative ∧ input.generated.nonnegative ∧ input.capacity.nonnegative ∧
    input.expelledFraction.fraction ∧ input.migrationSurvival.fraction ∧
    input.trapCapture.fraction ∧ input.carryOverRetention.fraction

instance (input : Inputs) : Decidable input.Valid := by
  unfold Inputs.Valid Band.fraction Band.nonnegative
  infer_instance

structure Flows where
  retained : Band
  expelled : Band
  unexpelled : Band
  migrationLoss : Band
  bypassed : Band
  captured : Band
  escaped : Band
  spilled : Band
  deriving DecidableEq, Repr

def Inputs.expected (input : Inputs) : Flows :=
  let expelled := input.generated.product input.expelledFraction
  let delivered := expelled.product input.migrationSurvival
  let captured := delivered.product input.trapCapture
  let carried := input.previous.product input.carryOverRetention
  let available : Band := (carried.1 + captured.1, carried.2 + captured.2)
  let cap := input.capacity
  { retained := (min available.1 cap.1, min available.2 cap.2)
    expelled := expelled
    unexpelled := input.generated.product input.expelledFraction.complement
    migrationLoss := expelled.product input.migrationSurvival.complement
    bypassed := delivered.product input.trapCapture.complement
    captured := captured
    escaped := input.previous.product input.carryOverRetention.complement
    spilled := (max 0 (available.1 - cap.2), max 0 (available.2 - cap.1)) }

private theorem Inputs.escape_sound (input : Inputs) (valid : input.Valid) {previous carry : ℚ}
    (stock : input.previous.contains previous) (fraction : input.carryOverRetention.contains carry) :
    input.expected.escaped.contains (previous * (1 - carry)) := by
  have stockNonneg := valid.1.1
  have limit : input.carryOverRetention.2 ≤ 1 := valid.2.2.2.2.2.2.2
  have actualNonneg := stockNonneg.trans stock.1
  have upperNonneg := actualNonneg.trans stock.2
  have actualCarryLe := fraction.2.trans limit
  change input.previous.1 * (1 - input.carryOverRetention.2) ≤ previous * (1 - carry) ∧
    previous * (1 - carry) ≤ input.previous.2 * (1 - input.carryOverRetention.1)
  exact ⟨(mul_le_mul_of_nonneg_right stock.1 (sub_nonneg.mpr limit)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left fraction.2 1) actualNonneg),
    (mul_le_mul_of_nonneg_right stock.2 (sub_nonneg.mpr actualCarryLe)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left fraction.1 1) upperNonneg)⟩

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  thermalRequest : Original
  law : Original
  report : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.thermalRequest.measuredDigest,
    documents.law.measuredDigest, documents.report.measuredDigest]

structure Selected where
  pins : List String
  formation : String
  trap : String
  datedHistory : String
  thermalHistory : String
  olderEvent : String
  firstCheckpoint : String

structure Parsed where
  inputs : Inputs
  reported : Flows

private def order := "carry-over-retention-then-end-of-stage-delivery-then-spill/v1"

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def at? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def band? (bits : Nat) : Value → Option Band
  | .array [lo, hi] => do return (← rational? bits lo, ← rational? bits hi)
  | _ => none

private def oneBand? : Value → Option Band
  | .array [range] => band? 4096 range
  | _ => none

private def caseField (fields : List (String × Value)) (name expected : String) : Option Unit :=
  field? fields name >>= literal? expected

private def requestFields := ["format", "thermal_request", "charge_law", "formation", "trap", "checkpoint", "quantity"]
private def thermalFields := ["format", "request_id", "formation", "chronology", "checkpoints_oldest_first",
  "model", "observations"]
private def lawFields := ["format", "order", "formation", "trap", "source_rock_tonnes", "initial_retained_kg", "stages"]
private def nonqualification := ["joint_attainability_established", "migration_law_empirically_qualified",
  "reservoir_presence_established", "production_established", "native_proof_established"]
private def reportFields := ["format", "status", "formation", "trap", "checkpoint", "quantity", "unit", "order",
  "scenarios", "request", "charge_law", "thermal_request", "originals", "support"] ++ nonqualification

private def decodeScope (selected : Selected) (documents : Documents) (limits : Limits) : Option Parsed := do
  let request ← decodeBytes (object? requestFields) documents.request.bytes limits
  let thermal ← decodeBytes (object? thermalFields) documents.thermalRequest.bytes limits
  let law ← decodeBytes (object? lawFields) documents.law.bytes limits
  let report ← decodeBytes (object? reportFields) documents.report.bytes limits
  caseField request "format" "scicert-reservoir-charge-request/1"
  caseField thermal "format" "scicert-basin-thermal-history-request/1"
  caseField law "format" "scicert-stagewise-petroleum-charge/1"
  caseField report "format" "scicert-reservoir-charge-result/1"
  caseField report "status" "OPEN"
  caseField report "unit" "kg"
  caseField report "support" "outer bounds after dated controls and source-rock fit measurements"
  caseField report "request" documents.request.measuredDigest
  let _ ← [request, thermal, law, report].mapM (fun fields => caseField fields "formation" selected.formation)
  let _ ← [request, law, report].mapM (fun fields => caseField fields "trap" selected.trap)
  let _ ← [law, report].mapM (fun fields => caseField fields "order" order)
  let _ ← [request, report].mapM (fun fields => do
    caseField fields "thermal_request" documents.thermalRequest.measuredDigest
    caseField fields "charge_law" documents.law.measuredDigest
    caseField fields "checkpoint" selected.firstCheckpoint
    caseField fields "quantity" "retained")
  let _ ← nonqualification.mapM (fun flag => same (field? report flag = some (.bool false)))
  let .array originals ← field? report "originals" | none
  let .string chronology ← field? thermal "chronology" | none
  let .string thermalModel ← field? thermal "model" | none
  let thermalPins := [chronology, thermalModel, documents.thermalRequest.measuredDigest, documents.law.measuredDigest]
  same (thermalPins.Nodup ∧ thermalPins.all Graph.digestSyntax = true ∧
    ∀ pin ∈ thermalPins, .string pin ∈ originals)
  let .array timeline ← field? thermal "checkpoints_oldest_first" | none
  let .string older :: .string first :: otherEvents := timeline | none
  same (older = selected.olderEvent ∧ first = selected.firstCheckpoint ∧ timeline.Nodup ∧ otherEvents.length ≤ 23)
  let .array (firstLaw :: remaining) ← field? law "stages" | none
  same (remaining.length = otherEvents.length)
  let stage ← object? ["older_event", "younger_event", "capacity_kg", "expelled_fraction",
    "migration_survival", "trap_capture", "carry_over_retention"] firstLaw
  caseField stage "older_event" older
  caseField stage "younger_event" first
  let branch ← field? report "scenarios" >>= (at? · selected.datedHistory) >>= (at? · selected.thermalHistory)
  let checkpoint ← at? branch "stage_mass_kg" >>= (at? · first)
  same (at? branch "requested_mass_kg" = at? checkpoint "retained")
  let run := fun name => at? checkpoint name >>= oneBand?
  let fraction := fun name => field? stage name >>= band? 96
  let inputs : Inputs := ⟨← field? law "initial_retained_kg" >>= band? 96, ← run "generated",
    ← fraction "expelled_fraction", ← fraction "migration_survival", ← fraction "trap_capture",
    ← fraction "carry_over_retention", ← field? stage "capacity_kg" >>= band? 96⟩
  let output : Flows := ⟨← run "retained", ← run "expelled", ← run "unexpelled", ← run "migration_loss",
    ← run "bypassed", ← run "captured", ← run "escaped", ← run "spilled"⟩
  return ⟨inputs, output⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  parsed : Parsed
  originals_exact : documents.pins = selected.pins
  scope_exact : decodeScope selected documents limits = some parsed
  valid : parsed.inputs.Valid
  flows_exact : parsed.reported = parsed.inputs.expected

inductive Failure where
  | originalMismatch
  | scopeRejected
  | invalidInputs
  | flowMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if originals : documents.pins = selected.pins then
    if selected.pins.Nodup ∧ selected.pins.all Graph.digestSyntax = true then
      match decoded : decodeScope selected documents limits with
      | none => .error .scopeRejected
      | some parsed =>
        if valid : parsed.inputs.Valid then
          if flows : parsed.reported = parsed.inputs.expected then .ok ⟨parsed, originals, decoded, valid, flows⟩
          else .error .flowMismatch
        else .error .invalidInputs
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.escape_encloses {selected documents limits} (checked : Checked selected documents limits)
    {previous carry : ℚ} (stock : checked.parsed.inputs.previous.contains previous)
    (fraction : checked.parsed.inputs.carryOverRetention.contains carry) :
    checked.parsed.reported.escaped.contains (previous * (1 - carry)) := by
  rw [checked.flows_exact]
  exact checked.parsed.inputs.escape_sound checked.valid stock fraction

#print axioms stageMass_closes
#print axioms Checked.flows_exact
#print axioms Checked.escape_encloses

end GeoLean.ReservoirFormation.R04.CarryOverLoss
