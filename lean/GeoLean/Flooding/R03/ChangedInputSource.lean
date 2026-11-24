import GeoLean.Foundation.HydraulicWitnessApplicability
import GeoLean.Validation.SharedSystematicConsistency

/-! Registered Flooding R03 forcing control for final depth at one exact cell.
The proof uses two already admitted run certificates and the original target
map, plan and witnesses. Physical enclosure and authenticated custody are
premises; the verdict concerns the directed change between those enclosures. -/
namespace GeoLean.Flooding.R03.ChangedInputSource

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open GeoLean.Foundation.HydraulicWitnessApplicability (Original Originals Selection Context Inputs)
open Set

open GeoLean.Foundation

inductive Direction where
  | increase
  | decrease
  deriving DecidableEq

inductive Decision where
  | meets
  | misses
  | unresolved
  deriving DecidableEq

def Direction.effect (direction : Direction) (baseline changed : ℝ) : ℝ :=
  match direction with
  | .increase => changed - baseline
  | .decrease => baseline - changed

def Direction.enclosure (direction : Direction) (baseline changed : Band) : Band :=
  match direction with
  | .increase => (changed.1 - baseline.2, changed.2 - baseline.1)
  | .decrease => (baseline.1 - changed.2, baseline.2 - changed.1)

theorem Direction.encloses (direction : Direction) (baseline changed : Band) {before after : ℝ}
    (beforeEnclosed : before ∈ realBand baseline) (afterEnclosed : after ∈ realBand changed) :
    direction.effect before after ∈ realBand (direction.enclosure baseline changed) := by
  cases direction
  · simpa only [Direction.effect, Direction.enclosure, realBand, mem_Icc, Rat.cast_sub] using
      (show (changed.1 : ℝ) - baseline.2 ≤ after - before ∧
        after - before ≤ (changed.2 : ℝ) - baseline.1 from
        ⟨sub_le_sub afterEnclosed.1 beforeEnclosed.2, sub_le_sub afterEnclosed.2 beforeEnclosed.1⟩)
  · simpa only [Direction.effect, Direction.enclosure, realBand, mem_Icc, Rat.cast_sub] using
      (show (baseline.1 : ℝ) - changed.2 ≤ before - after ∧
        before - after ≤ (baseline.2 : ℝ) - changed.1 from
        ⟨sub_le_sub beforeEnclosed.1 afterEnclosed.2, sub_le_sub beforeEnclosed.2 afterEnclosed.1⟩)

def assess (bound : Band) (minimum : ℚ) : Decision :=
  if minimum ≤ bound.1 then .meets
  else if bound.2 < minimum then .misses else .unresolved

theorem assess_sound (bound : Band) (minimum : ℚ) {actual : ℝ} (enclosed : actual ∈ realBand bound) :
    (assess bound minimum = .meets → (minimum : ℝ) ≤ actual) ∧
    (assess bound minimum = .misses → actual < (minimum : ℝ)) := by
  by_cases meets : minimum ≤ bound.1
  · have realMeets : (minimum : ℝ) ≤ bound.1 := by exact_mod_cast meets
    exact ⟨fun _ => realMeets.trans enclosed.1, by simp [assess, meets]⟩
  · by_cases misses : bound.2 < minimum
    · have realMisses : (bound.2 : ℝ) < minimum := by exact_mod_cast misses
      exact ⟨by simp [assess, meets, misses], fun _ => enclosed.2.trans_lt realMisses⟩
    · simp [assess, meets, misses]

structure Plan where
  baselineProtocol : String
  changedProtocol : String
  reviewer : String
  cell : String
  direction : Direction
  minimum : ℚ

structure Targets where
  model : String
  mesh : String
  equations : String
  context : Context

structure Approved where
  plan : String
  targetMap : String
  equations : String
  reviewer : String
  plannedAt : Nat

structure Documents where
  plan : Original
  targetMap : Original
  equations : Original

private def text? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def digest? (value : Value) : Option String := do
  let pin ← text? value
  guard (Graph.digestSyntax pin)
  return pin

private def direction? : Value → Option Direction
  | .string "INCREASE" => some .increase
  | .string "DECREASE" => some .decrease
  | _ => none

def decodePlan (value : Value) : Option Plan := do
  let fields ← object? ["format", "case_id", "regime_cell", "baseline_protocol_sha256",
    "changed_protocol_sha256", "changed_role", "reviewer", "effect"] value
  literal? "scicert-flood-wet-dry-control-plan/1" (← field? fields "format")
  literal? "FLOODING" (← field? fields "case_id")
  literal? "wet_dry_shocks_structures_and_sediment" (← field? fields "regime_cell")
  literal? "forcing" (← field? fields "changed_role")
  let effect ← field? fields "effect" >>= object? ["quantity", "direction", "minimum_change", "cell"]
  literal? "final_depth_m" (← field? effect "quantity")
  let cell ← field? effect "cell" >>= text?
  guard (cell.length ≤ 128)
  let minimum ← field? effect "minimum_change" >>= rational? 96
  guard (0 < minimum)
  return ⟨← field? fields "baseline_protocol_sha256" >>= digest?,
    ← field? fields "changed_protocol_sha256" >>= digest?, ← field? fields "reviewer" >>= text?,
    cell, ← field? effect "direction" >>= direction?, minimum⟩

/-- Read the adopted target support with the same context decoder as the
applicable endpoint request. The witness binding is supplied by that request. -/
def decodeTargets (witness : String) (value : Value) : Option Targets := do
  let fields ← object? ["format", "case_id", "regime_cell", "model_sha256", "mesh_sha256", "equations_sha256",
    "scope", "wet_depth_m", "budget_tolerances", "required_outputs"] value
  literal? "scicert-flooding-r03-target-map/1" (← field? fields "format")
  literal? "FLOODING" (← field? fields "case_id")
  literal? "wet_dry_shocks_structures_and_sediment" (← field? fields "regime_cell")
  let outputs ← field? fields "required_outputs" >>= array? text?
  guard (outputs = ["flood_depth", "inundation_extent", "water_sediment_budget", "hydrograph", "arrival",
    "recession"])
  let endpoint ← HydraulicWitnessApplicability.decodeEndpoint (.object [
    ("format", .string "scicert-flood-wet-dry-endpoints-request/1"),
    ("model", ← field? fields "model_sha256"), ("mesh", ← field? fields "mesh_sha256"),
    ("witness", .string witness), ("scope", ← field? fields "scope"),
    ("wet_depth_m", ← field? fields "wet_depth_m"), ("budget_tolerances", ← field? fields "budget_tolerances")])
  return ⟨endpoint.model, endpoint.mesh, ← field? fields "equations_sha256" >>= digest?, endpoint.context⟩

def decodeFinalDepth (cell : String) (value : Value) : Option Band := do
  let .object fields := value | none
  let .object cells ← field? fields "cells" | none
  let row ← field? cells cell >>= object? ["initial_depth_m", "final_depth_m", "initial_sediment_kg",
    "final_sediment_kg", "net_water_source_m3", "net_sediment_source_kg"]
  let [lower, upper] ← field? row "final_depth_m" >>= array? (rational? 96) | none
  guard (0 ≤ lower ∧ lower ≤ upper)
  return (lower, upper)

def ForcingOnly (baseline changed : Inputs) : Prop :=
  baseline.model = changed.model ∧ baseline.mesh = changed.mesh ∧ baseline.structures = changed.structures ∧
    baseline.boundary = changed.boundary ∧ baseline.forcing ≠ changed.forcing

instance (baseline changed : Inputs) : Decidable (ForcingOnly baseline changed) := by
  unfold ForcingOnly
  infer_instance

structure Checked (approved : Approved) (original : Documents) {baseline changed : Selection}
    {baselineRaw changedRaw : Originals} {limits : Limits}
    (before : HydraulicWitnessApplicability.Checked baseline baselineRaw limits)
    (after : HydraulicWitnessApplicability.Checked changed changedRaw limits) where
  plan : HydraulicWitnessApplicability.Decoded decodePlan original.plan limits
  targets : HydraulicWitnessApplicability.Decoded (decodeTargets baseline.witness) original.targetMap limits
  original_exact : original.plan.measuredDigest = approved.plan ∧ original.targetMap.measuredDigest = approved.targetMap ∧
    original.equations.measuredDigest = approved.equations
  plan_exact : plan.val.baselineProtocol = baseline.protocol ∧ plan.val.changedProtocol = changed.protocol ∧
    plan.val.reviewer = approved.reviewer
  one_change : ForcingOnly before.protocol.val.inputs after.protocol.val.inputs
  common_context : targets.val.equations = approved.equations ∧
    targets.val.model = before.endpoint.val.model ∧ targets.val.mesh = before.endpoint.val.mesh ∧
    targets.val.context = before.endpoint.val.context ∧ before.endpoint.val.context = after.endpoint.val.context
  same_producer : before.protocol.val.producer = after.protocol.val.producer ∧
    before.observation.val.implementation = after.observation.val.implementation
  distinct_runs : baseline.protocol ≠ changed.protocol ∧ baseline.observation ≠ changed.observation ∧
    before.protocol.val.runId ≠ after.protocol.val.runId ∧ before.protocol.val.workload ≠ after.protocol.val.workload
  prospective : before.protocol.val.registered ≤ approved.plannedAt ∧ after.protocol.val.registered ≤ approved.plannedAt ∧
    approved.plannedAt < before.observation.val.started ∧ approved.plannedAt < after.observation.val.started
  beforeDepth : HydraulicWitnessApplicability.Decoded (decodeFinalDepth plan.val.cell) baselineRaw.witness limits
  afterDepth : HydraulicWitnessApplicability.Decoded (decodeFinalDepth plan.val.cell) changedRaw.witness limits

inductive Failure where
  | originalMismatch | planRejected | targetRejected | planMismatch | sourceChange
  | contextMismatch | producerMismatch | reusedRun | chronologyMismatch | depthRejected
  deriving DecidableEq, Repr

private def require (p : Prop) [Decidable p] (failure : Failure) : Except Failure (PLift p) :=
  if proof : p then .ok ⟨proof⟩ else .error failure

private def read {α : Type} (decode : Value → Option α) (original : Original) (limits : Limits)
    (failure : Failure) : Except Failure (HydraulicWitnessApplicability.Decoded decode original limits) :=
  match exact : decodeBytes decode original.contents limits with
  | none => .error failure
  | some result => .ok ⟨result, exact⟩

def check (approved : Approved) (original : Documents) {baseline changed : Selection}
    {baselineRaw changedRaw : Originals} {limits : Limits}
    (before : HydraulicWitnessApplicability.Checked baseline baselineRaw limits)
    (after : HydraulicWitnessApplicability.Checked changed changedRaw limits) :
    Except Failure (Checked approved original before after) := do
  let pins ← require (original.plan.measuredDigest = approved.plan ∧
    original.targetMap.measuredDigest = approved.targetMap ∧ original.equations.measuredDigest = approved.equations)
    .originalMismatch
  let plan ← read decodePlan original.plan limits .planRejected
  let targets ← read (decodeTargets baseline.witness) original.targetMap limits .targetRejected
  let selected ← require (plan.val.baselineProtocol = baseline.protocol ∧ plan.val.changedProtocol = changed.protocol ∧
    plan.val.reviewer = approved.reviewer) .planMismatch
  let roles ← require (ForcingOnly before.protocol.val.inputs after.protocol.val.inputs) .sourceChange
  let context ← require (targets.val.equations = approved.equations ∧ targets.val.model = before.endpoint.val.model ∧
    targets.val.mesh = before.endpoint.val.mesh ∧ targets.val.context = before.endpoint.val.context ∧
    before.endpoint.val.context = after.endpoint.val.context) .contextMismatch
  let producer ← require (before.protocol.val.producer = after.protocol.val.producer ∧
    before.observation.val.implementation = after.observation.val.implementation) .producerMismatch
  let runs ← require (baseline.protocol ≠ changed.protocol ∧ baseline.observation ≠ changed.observation ∧
    before.protocol.val.runId ≠ after.protocol.val.runId ∧ before.protocol.val.workload ≠ after.protocol.val.workload)
    .reusedRun
  let prospective ← require (before.protocol.val.registered ≤ approved.plannedAt ∧
    after.protocol.val.registered ≤ approved.plannedAt ∧ approved.plannedAt < before.observation.val.started ∧
    approved.plannedAt < after.observation.val.started) .chronologyMismatch
  let first ← read (decodeFinalDepth plan.val.cell) baselineRaw.witness limits .depthRejected
  let second ← read (decodeFinalDepth plan.val.cell) changedRaw.witness limits .depthRejected
  return ⟨plan, targets, pins.down, selected.down, roles.down, context.down, producer.down, runs.down,
    prospective.down, first, second⟩

def Checked.directed {approved original baseline changed baselineRaw changedRaw limits}
    {before : HydraulicWitnessApplicability.Checked baseline baselineRaw limits} {after : HydraulicWitnessApplicability.Checked changed changedRaw limits}
    (proof : Checked approved original before after) : Band :=
  proof.plan.val.direction.enclosure proof.beforeDepth.val proof.afterDepth.val

def Checked.decision {approved original baseline changed baselineRaw changedRaw limits}
    {before : HydraulicWitnessApplicability.Checked baseline baselineRaw limits} {after : HydraulicWitnessApplicability.Checked changed changedRaw limits}
    (proof : Checked approved original before after) : Decision :=
  assess proof.directed proof.plan.val.minimum

theorem Checked.effect_correct {approved original baseline changed baselineRaw changedRaw limits}
    {before : HydraulicWitnessApplicability.Checked baseline baselineRaw limits} {after : HydraulicWitnessApplicability.Checked changed changedRaw limits}
    (proof : Checked approved original before after) {x y : ℝ}
    (baselineEnclosure : x ∈ realBand proof.beforeDepth.val) (changedEnclosure : y ∈ realBand proof.afterDepth.val) :
    let effect := proof.plan.val.direction.effect x y
    effect ∈ realBand proof.directed ∧
      (proof.decision = .meets → (proof.plan.val.minimum : ℝ) ≤ effect) ∧
      (proof.decision = .misses → effect < (proof.plan.val.minimum : ℝ)) := by
  have enclosed : proof.plan.val.direction.effect x y ∈ realBand proof.directed :=
    proof.plan.val.direction.encloses proof.beforeDepth.val proof.afterDepth.val baselineEnclosure changedEnclosure
  exact ⟨enclosed, assess_sound proof.directed proof.plan.val.minimum enclosed⟩

#print axioms Direction.encloses
#print axioms assess_sound
#print axioms Checked.effect_correct

end GeoLean.Flooding.R03.ChangedInputSource
