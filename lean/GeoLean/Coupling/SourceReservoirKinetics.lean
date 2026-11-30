import GeoLean.Coupling.SourceReservoirOriginalCharge
import GeoLean.Statistics.PoissonCountBounds

/-! Replay selected geological source conversion, migration and trap retention
on the shared original fit ordinate. The heat rates and physical stage laws
are selected premises. The verifier checks their published rational bands. -/
namespace GeoLean.Coupling.SourceReservoirKinetics

open GeoLean.Wire
open GeoLean.Coupling.TimeGeologyReceiverInput (Arms Original)
open GeoLean.Statistics.PoissonCountBounds (expNegativeBand)

private abbrev Object := List (String × Value)
private abbrev Band := ℚ × ℚ
private abbrev Stages := List (String × Band)
private def context := ["formation", "trap", "frame", "section"]
private def channels := ["oil_kg_c", "gas_kg_c"]
private def scenarios := ["baseline", "age", "supply", "heat"]
private def scale : ℚ := 2 ^ (192 : Nat)

private def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def named (row : Object) (key value : String) : Option Unit :=
  Fields.field? row key >>= Fields.literal? value

private def pair? (bits : Nat) (value : Value) : Option Band := do
  let .array [lo, hi] := value | none
  return (← Fields.rational? bits lo, ← Fields.rational? bits hi)

private def band? (bits : Nat) (value : Value) : Option Band := do
  let (lo, hi) ← pair? bits value
  guard (0 ≤ lo ∧ lo ≤ hi)
  return (lo, hi)

private def bounded? (value : Value) : Option Band := do
  let bounds ← band? 96 value
  guard (bounds.2 ≤ 1)
  return bounds

private def roundDown (value : ℚ) : ℚ := (↑(⌊value * scale⌋ : Int) : ℚ) / scale
private def roundUp (value : ℚ) : ℚ := (↑(⌈value * scale⌉ : Int) : ℚ) / scale

private theorem scale_positive : 0 < scale := by unfold scale; positivity

theorem rounds_outward (value : ℚ) : roundDown value ≤ value ∧ value ≤ roundUp value := by
  unfold roundDown roundUp
  exact ⟨(div_le_iff₀ scale_positive).mpr (Int.floor_le _),
    (le_div_iff₀ scale_positive).mpr (Int.le_ceil _)⟩

private def reduce : Nat → ℚ → ℚ × Nat
  | 0, dose => (dose, 0)
  | n + 1, dose =>
    if dose ≤ 1 then (dose, 0) else
      let (reduced, count) := reduce n (dose / 2)
      (reduced, count + 1)

/-- Match the producer's selected reciprocal Taylor and dyadic grid policy. -/
def survival (dose : ℚ) : Band :=
  if dose = 0 then (1, 1)
  else if 192 ≤ dose then (0, 1 / scale)
  else
    let (reduced, halvings) := reduce 8 dose
    let bounds := expNegativeBand reduced
    (List.range halvings).foldl
      (fun (lo, hi) _ => (roundDown (lo * lo), roundUp (hi * hi)))
      (roundDown bounds.1, roundUp bounds.2)

private def multiply (a b : Band) : Band := (a.1 * b.1, a.2 * b.2)
private def complement (a : Band) : Band := (1 - a.2, 1 - a.1)
private def hull (a b : Band) : Band := (min a.1 b.1, max a.2 b.2)
private def sorted (a b : ℚ) : Band := (min a b, max a b)

private structure Law where
  share : ℚ
  capacity : Band
  expelled : Band
  survival : Band
  capture : Band
  carryOver : Band

private def law? (value : Value) : Option Law := do
  let row ← Fields.object? ["initial_potential_fraction", "capacity_kg_c", "expelled_fraction", "migration_survival",
    "trap_capture", "carry_over_retention"] value
  let get := Fields.field? row
  let share ← get "initial_potential_fraction" >>= Fields.rational? 96
  guard (0 ≤ share ∧ share ≤ 1)
  return ⟨share, ← get "capacity_kg_c" >>= band? 96, ← get "expelled_fraction" >>= bounded?,
    ← get "migration_survival" >>= bounded?, ← get "trap_capture" >>= bounded?, ← get "carry_over_retention" >>= bounded?⟩

private def stages (carbon duration rate : Band) (law : Law) : Option Stages := do
  let potential := multiply carbon (law.share, law.share)
  let dose := multiply duration rate
  let converted := (1 - (survival dose.1).2, 1 - (survival dose.2).1)
  let generated := multiply potential converted
  let remaining := multiply potential (complement converted)
  let expelled := multiply generated law.expelled
  let delivered := multiply expelled law.survival
  let captured := multiply delivered law.capture
  let atCharge := (min captured.1 law.capacity.1, min captured.2 law.capacity.2)
  let retained := multiply atCharge law.carryOver
  let escaped := multiply atCharge (complement law.carryOver)
  let unexpelled := multiply generated (complement law.expelled)
  let migrationLoss := multiply expelled (complement law.survival)
  let bypassed := multiply delivered (complement law.capture)
  let spilled := (max 0 (captured.1 - law.capacity.2), max 0 (captured.2 - law.capacity.1))
  let sinks := [unexpelled, migrationLoss, bypassed, spilled, escaped]
  let losses := (max ((sinks.map Prod.fst).sum) (generated.1 - retained.2),
                 min ((sinks.map Prod.snd).sum) (generated.2 - retained.1))
  guard (0 ≤ retained.1 ∧ retained.1 ≤ retained.2 ∧ retained.2 ≤ generated.2 ∧ generated.2 ≤ potential.2)
  guard (0 ≤ losses.1 ∧ losses.1 ≤ losses.2)
  return [("initial_potential", potential), ("dose", dose), ("converted_fraction", converted),
    ("remaining_source", remaining), ("opening_retained", (0, 0)), ("generated", generated), ("expelled", expelled),
    ("retained", retained), ("unexpelled", unexpelled), ("migration_loss", migrationLoss), ("bypassed", bypassed),
    ("captured", captured), ("spilled", spilled), ("escaped", escaped), ("retained_at_charge", atCharge),
    ("cumulative_generated", generated), ("cumulative_losses", losses)]

private abbrev Components := List (String × Stages)

private def evaluate (laws : List (String × Law)) (rates : List (String × Band))
    (carbon duration : Band) : Option Components := do
  laws.mapM fun (name, law) => do
    let rate ← rates.lookup name
    return (name, ← stages carbon duration rate law)

private def sameBand (object : Object) (key : String) (expected : Band) : Option Unit := do
  let reported ← Fields.field? object key >>= band? 8192
  guard (reported = expected)

private def compareComponents (values : Components) (reported : Value) : Option Unit := do
  let records ← Fields.object? channels reported
  for (name, stages) in values do
    let row ← Fields.field? records name >>= Fields.object? (stages.map Prod.fst)
    for (key, band) in stages do
      sameBand row key band

private structure Sample where
  ordinate : ℚ
  duration : ℚ
  carbon : ℚ
  deriving DecidableEq

private def readSample (multiplier : ℚ) (vertex clock : Value) : Option Sample := do
  let vertex ← object? vertex
  let clock ← object? clock
  let (_, coordinate) ← Fields.field? vertex "parameters" >>= pair? 8192
  let carbon ← Fields.field? vertex "retained_carbon_kg" >>= Fields.rational? 8192
  let deposition ← Fields.field? clock "deposition" >>= Fields.rational? 8192
  let charge ← Fields.field? clock "charge" >>= Fields.rational? 8192
  return ⟨coordinate, deposition - charge, carbon * multiplier⟩

private def interpolate (a b : Sample) (fraction : ℚ) : Sample :=
  ⟨a.ordinate + fraction * (b.ordinate - a.ordinate),
   a.duration + fraction * (b.duration - a.duration), a.carbon + fraction * (b.carbon - a.carbon)⟩

private def mergeComponents (left right : Components) : Components :=
  List.zipWith (fun (name, stages) (_, peer) =>
    (name, List.zipWith (fun (key, band) (_, other) => (key, hull band other)) stages peer)) left right

private def refinedComponents (depth : Nat) (samples : List Sample) (original : Value)
    (laws : List (String × Law)) (rates : List (String × Band)) : Option Components := do
  let first ← samples.head?
  let lo := samples.foldl (fun a b => if b.ordinate < a.ordinate then b else a) first
  let hi := samples.foldl (fun a b => if a.ordinate < b.ordinate then b else a) first
  let width := hi.ordinate - lo.ordinate
  if width = 0 then
    guard (samples.all (fun sample => sample == lo))
  else
    guard (samples.all (fun sample => sample == interpolate lo hi ((sample.ordinate - lo.ordinate) / width)))
  let divisions := if width = 0 then 1 else 2 ^ depth
  let rows ← Fields.array? (Fields.object? ["fitted_ordinate", "duration_bp_years", "retained_carbon_kg", "components"]) original
  guard (rows.length = divisions)
  let subcells ← (List.range divisions).zip rows |>.mapM fun (index, row) => do
    let left := interpolate lo hi ((index : ℚ) / divisions)
    let right := interpolate lo hi ((index + 1 : ℚ) / divisions)
    let duration := sorted left.duration right.duration
    let carbon := sorted left.carbon right.carbon
    let projected ← evaluate laws rates carbon duration
    let ordinate ← Fields.field? row "fitted_ordinate" >>= pair? 8192
    guard (ordinate = (left.ordinate, right.ordinate))
    sameBand row "duration_bp_years" duration
    sameBand row "retained_carbon_kg" carbon
    let visible := projected.map (fun (name, stages) =>
      (name, stages.filter (fun stage => ["generated", "retained"].contains stage.1)))
    compareComponents visible (← Fields.field? row "components")
    return projected
  let head :: tail := subcells | none
  return tail.foldl mergeComponents head

private def checkCell (depth : Option Nat) (multiplier : ℚ) (laws : List (String × Law))
    (rates : List (String × Band)) (value : Value) : Option Unit := do
  let cell ← object? value
  let projected ← match depth with
    | none => do
      let source ← Fields.field? cell "source" >>= object?
      let carbon ← Fields.field? source "retained_carbon_kg" >>= band? 8192
      let duration ← Fields.field? cell "duration_bp_years" >>= band? 8192
      guard ((Fields.field? cell "joint_ordinate_subcells").isNone)
      evaluate laws rates carbon duration
    | some depth => do
      let vertices ← Fields.field? cell "vertices" >>= Fields.array? some
      let clocks ← Fields.field? cell "event_ages_bp_years" >>= Fields.array? some
      guard (vertices.length = clocks.length)
      let samples ← (vertices.zip clocks).mapM (fun (vertex, clock) => readSample multiplier vertex clock)
      refinedComponents depth samples (← Fields.field? cell "joint_ordinate_subcells") laws rates
  compareComponents projected (← Fields.field? cell "components")

private def heatRates (protocol : Object) (pin : String) (original : Original) : Option (List (String × Band)) := do
  guard (original.pin = pin)
  let row ← Fields.object? (["format", "component_rates_per_bp_year"] ++ context) original.value
  named row "format" "scicert-source-reservoir-heat-inputs/1"
  for key in context do
    let expected ← Fields.field? protocol key >>= text?
    named row key expected
  let rates ← Fields.field? row "component_rates_per_bp_year" >>= Fields.object? channels
  rates.mapM fun (name, value) => return (name, ← band? 96 value)

private def carbonMultiplier (source : SourceReservoirOriginalCharge.SupplyOriginals) : Option ℚ := do
  let document ← object? source.carbon.value
  let multiplier ← Fields.field? document "organic_carbon_multiplier" >>= Fields.rational? 96
  guard (0 < multiplier)
  return multiplier

/-- Consume only the selected geological charge and two original heat records.
The existing original-charge replay checks upstream allocation and receiver identity. -/
def replay (charge : SourceReservoirOriginalCharge.Originals) (heat : Arms Original) : Option Unit := do
  let _ ← SourceReservoirOriginalCharge.replay charge
  let protocol ← object? charge.protocol.value
  let roots ← Fields.field? protocol "heat" >>= Fields.object? ["baseline", "changed"]
  let baseline ← heatRates protocol (← Fields.field? roots "baseline" >>= text?) heat.baseline
  let changed ← heatRates protocol (← Fields.field? roots "changed" >>= text?) heat.changed
  guard (heat.baseline.pin ≠ heat.changed.pin ∧ ¬ List.Perm baseline changed)
  let law ← object? charge.law.value
  let stages ← Fields.field? law "components" >>= Fields.object? channels
  let laws ← stages.mapM fun (name, value) => return (name, ← law? value)
  let depth ← (Fields.field? protocol "charge_refinement_depth").mapM (Fields.natural? 3)
  let result ← object? charge.result.value
  let variants ← Fields.field? result "scenarios" >>= Fields.object? scenarios
  for (arm, variant) in variants do
    let row ← object? variant
    let histories ← Fields.field? row "histories" >>= object?
    let rates := if arm = "heat" then changed else baseline
    let factor ← carbonMultiplier (if arm = "supply" then charge.supply.changed else charge.supply.baseline)
    for (_, value) in histories do
      let history ← Fields.object? ["facies_id", "cells"] value
      let cells ← Fields.field? history "cells" >>= Fields.array? some
      for cell in cells do
        checkCell depth factor laws rates cell

end GeoLean.Coupling.SourceReservoirKinetics
