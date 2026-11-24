import GeoLean.Coupling.WaterCarbonSupportStatement

/-! Check measured Water–Carbon slab geometry and optional fixed area factors.
Coordinate realization and reconstruction of clipped volumes are host premises. -/
namespace GeoLean.Coupling.WaterCarbonSlabWeights

open GeoLean.Coupling.WaterCarbonPrefix (Support)
open GeoLean.Coupling.WaterCarbonSupportStatement (decodeSupport)
open GeoLean.FEM.ConservativeCellTransfer
open GeoLean.Wire GeoLean.Wire.Fields

structure Selection where
  publication : String
  linkGraph : String
  contextDigest : String
  frame : String
  timeDatum : String
  support : Support
  knots : List ℚ
  slabDigests : List String

structure Edge where
  donor : String
  receiver : String
  amount : ℚ
  deriving DecidableEq

structure Areas where
  donors : List (String × ℚ)
  receivers : List (String × ℚ)
  edges : List Edge
  deriving DecidableEq

def Areas.weights (areas : Areas) : Weights (Fin areas.donors.length) (Fin areas.receivers.length) where
  sourceVolume donor := (areas.donors.get donor).2
  destinationVolume receiver := (areas.receivers.get receiver).2
  overlap receiver donor :=
    let source := (areas.donors.get donor).1
    let destination := (areas.receivers.get receiver).1
    match areas.edges.find? (fun edge => edge.donor == source && edge.receiver == destination) with
    | some edge => edge.amount
    | none => 0

def Areas.enrolled (areas : Areas) : Prop :=
  let donors := areas.donors.map Prod.fst
  let receivers := areas.receivers.map Prod.fst
  donors ≠ [] ∧ receivers ≠ [] ∧ donors.Nodup ∧ receivers.Nodup ∧
    (areas.edges.map (fun edge => (edge.donor, edge.receiver))).Nodup ∧
    (∀ edge ∈ areas.edges, edge.donor ∈ donors ∧ edge.receiver ∈ receivers ∧ 0 < edge.amount)

instance (areas : Areas) : Decidable areas.enrolled := by
  unfold Areas.enrolled
  infer_instance

def Areas.scale (area : Areas) (width : ℚ) : Areas :=
  ⟨area.donors.map (fun row => (row.1, width * row.2)),
    area.receivers.map (fun row => (row.1, width * row.2)),
    area.edges.map (fun edge => { edge with amount := width * edge.amount })⟩

structure Slab where
  digest : String
  ordinal : Nat
  start : ℚ
  stop : ℚ
  width : ℚ
  domainAreaTime : ℚ
  areas : Areas
  deriving DecidableEq

structure Profile where
  fixedAreas : Areas
  slabs : List Slab

def projectedSlabs (areas : Areas) : List ℚ → List String → Nat → List Slab
  | start :: stop :: knots, digest :: digests, ordinal =>
    let width := stop - start
    let scaled := areas.scale width
    ⟨digest, ordinal, start, stop, width, (scaled.donors.map Prod.snd).sum, scaled⟩ ::
      projectedSlabs areas (stop :: knots) digests (ordinal + 1)
  | _, _, _ => []

def Profile.valid (profile : Profile) (selected : Selection) : Prop :=
  profile.fixedAreas.enrolled ∧ Balanced profile.fixedAreas.weights ∧
    profile.slabs ≠ [] ∧ profile.slabs.length + 1 = selected.knots.length ∧
    profile.slabs.map Slab.digest = selected.slabDigests ∧ selected.slabDigests.Nodup ∧
    (∀ slab ∈ profile.slabs, 0 < slab.width) ∧
    profile.slabs = projectedSlabs profile.fixedAreas selected.knots selected.slabDigests 0

instance (profile : Profile) (selected : Selection) : Decidable (profile.valid selected) := by
  unfold Profile.valid
  infer_instance

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def period? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let .array [start, stop] := value | none
  return (← rational? bits start, ← rational? bits stop)

private def contextMatches (bits : Nat) (selected : Selection) (value : Value) : Option Unit := do
  let fields ← object? ["publication_sha256", "link_graph_sha256", "support", "clock"] value
  literal? selected.publication (← field? fields "publication_sha256")
  literal? selected.linkGraph (← field? fields "link_graph_sha256")
  let support ← field? fields "support" >>= decodeSupport
  guard (support = selected.support)
  let clock ← field? fields "clock" >>= object? ["axes", "frame", "time_datum", "space_unit",
    "time_unit", "window", "time_epoch", "vertex_times"]
  literal? selected.frame (← field? clock "frame")
  literal? selected.timeDatum (← field? clock "time_datum")
  literal? "m" (← field? clock "space_unit")
  literal? "s" (← field? clock "time_unit")
  let steps ← field? clock "vertex_times" >>= array? (rational? bits)
  guard (steps = selected.knots)
  let (opening, closing) ← field? clock "window" >>= period? bits
  guard (steps.head? = some opening ∧ steps.getLast? = some closing)

private def table? (bits : Nat) (value : Value) : Option (List (String × ℚ)) := do
  let .object rows := value | none
  rows.mapM fun (name, amount) => return (name, ← rational? bits amount)

private def edge? (bits : Nat) (amountName : String) (value : Value) : Option Edge := do
  let fields ← object? ["donor", "receiver", amountName] value
  return ⟨← field? fields "donor" >>= text?, ← field? fields "receiver" >>= text?,
    ← field? fields amountName >>= rational? bits⟩

private def fixedAreas? (bits : Nat) (value : Value) : Option Areas := do
  let fields ← object? ["status", "donor_areas", "receiver_areas", "overlap_areas"] value
  literal? "AVAILABLE" (← field? fields "status")
  return ⟨← field? fields "donor_areas" >>= table? bits,
    ← field? fields "receiver_areas" >>= table? bits,
    ← field? fields "overlap_areas" >>= array? (edge? bits "area")⟩

private def slab? (bits : Nat) (selected : Selection) (value : Value) : Option Slab := do
  let fields ← object? ["sha256", "support_context_sha256", "index", "time_interval", "width",
    "domain_area_time", "donor_area_time", "receiver_area_time", "overlap_area_time"] value
  literal? selected.contextDigest (← field? fields "support_context_sha256")
  let (start, stop) ← field? fields "time_interval" >>= period? bits
  let areas : Areas := ⟨← field? fields "donor_area_time" >>= table? bits,
    ← field? fields "receiver_area_time" >>= table? bits,
    ← field? fields "overlap_area_time" >>= array? (edge? bits "area_time")⟩
  return ⟨← field? fields "sha256" >>= text?, ← field? fields "index" >>= natural? selected.knots.length,
    start, stop, ← field? fields "width" >>= rational? bits,
    ← field? fields "domain_area_time" >>= rational? bits, areas⟩

private def decodeSlabEnvelope (bits : Nat) (selected : Selection) (value : Value) :
    Option (List Slab × Value) := do
  let fields ← object? ["format", "context", "context_sha256", "slabs", "fixed_weight_factorization"] value
  literal? "geolean-water-carbon-time-slab-geometry/1" (← field? fields "format")
  literal? selected.contextDigest (← field? fields "context_sha256")
  contextMatches bits selected (← field? fields "context")
  return (← field? fields "slabs" >>= array? (slab? bits selected),
    ← field? fields "fixed_weight_factorization")

def decodeProfile (bits : Nat) (selected : Selection) (value : Value) : Option Profile := do
  let (slabs, factorization) ← decodeSlabEnvelope bits selected value
  return ⟨← fixedAreas? bits factorization, slabs⟩

structure Checked (limits : Limits) (bits : Nat) (selected : Selection) (raw : List UInt8) where
  profile : Profile
  decoded : decodeBytes (decodeProfile bits selected) raw limits = some profile
  sound : profile.valid selected

def check (limits : Limits) (bits : Nat) (selected : Selection) (raw : List UInt8) :
    Option (Checked limits bits selected raw) :=
  match decoded : decodeBytes (decodeProfile bits selected) raw limits with
  | none => none
  | some profile => if h : profile.valid selected then some ⟨profile, decoded, h⟩ else none

theorem Checked.balanced {limits bits selected raw} (result : Checked limits bits selected raw) :
    Balanced result.profile.fixedAreas.weights :=
  result.sound.2.1

theorem Checked.factorization {limits bits selected raw} (result : Checked limits bits selected raw) :
    (∀ slab ∈ result.profile.slabs, 0 < slab.width) ∧
    result.profile.slabs = projectedSlabs result.profile.fixedAreas selected.knots selected.slabDigests 0 :=
  result.sound.2.2.2.2.2.2

theorem Checked.original {limits bits selected raw} (result : Checked limits bits selected raw) :
    ∃ value, Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value ∧
      decodeProfile bits selected value = some result.profile :=
  decodeBytes_sound result.decoded

private theorem decideOption {α : Type} {checked : Option α}
    (result : {accepted : Bool // checked.isSome = accepted}) :
    if result.val then ∃ admission, checked = some admission else checked = none := by
  obtain ⟨accepted, h⟩ := result
  cases accepted with
  | false =>
    change checked = none
    cases checked <;> simp_all
  | true =>
    change ∃ certificate, checked = some certificate
    cases checked <;> simp_all

theorem decideChecked {limits bits selected raw}
    (result : {accepted : Bool // (check limits bits selected raw).isSome = accepted}) :
    if result.val then ∃ admission, check limits bits selected raw = some admission
    else check limits bits selected raw = none :=
  decideOption result

structure TimeIndexedSelection where
  clock : Selection
  domainAreas : List ℚ

private def unavailable? (value : Value) : Option Unit := do
  let fields ← object? ["status", "reason"] value
  literal? "UNAVAILABLE" (← field? fields "status")
  let reason ← field? fields "reason" >>= text?
  guard (reason = "CELL_ROSTER_VARIES_BY_SLAB" ∨ reason = "NORMALIZED_AREAS_VARY_BY_SLAB")

def decodeTimeIndexed (bits : Nat) (selected : Selection) (value : Value) : Option (List Slab) := do
  let (slabs, factorization) ← decodeSlabEnvelope bits selected value
  let _ ← (fixedAreas? bits factorization).map (fun _ => ()) <|> unavailable? factorization
  return slabs

def Slab.localCoverage (slab : Slab) : Prop :=
  slab.areas.enrolled ∧ Balanced slab.areas.weights ∧ 0 < slab.domainAreaTime ∧
    (slab.areas.donors.map Prod.snd).sum = slab.domainAreaTime ∧
    (slab.areas.receivers.map Prod.snd).sum = slab.domainAreaTime

instance (slab : Slab) : Decidable slab.localCoverage := by
  unfold Slab.localCoverage
  infer_instance

def orderedClock (selected : Selection) (slabs : List Slab) : Prop :=
  slabs ≠ [] ∧ slabs.length + 1 = selected.knots.length ∧
    slabs.map Slab.digest = selected.slabDigests ∧ selected.slabDigests.Nodup ∧
    slabs.map (fun row => (row.start, row.stop)) = selected.knots.zip (selected.knots.drop 1) ∧
    (∀ row ∈ slabs.zipIdx, row.1.ordinal = row.2 ∧ 0 < row.1.width ∧
      row.1.width = row.1.stop - row.1.start)

instance (selected : Selection) (slabs : List Slab) : Decidable (orderedClock selected slabs) := by
  unfold orderedClock
  infer_instance

structure TimeIndexedValid (selected : TimeIndexedSelection) (slabs : List Slab) : Prop where
  clock : orderedClock selected.clock slabs
  measured : slabs.map Slab.domainAreaTime = selected.domainAreas
  coverage : ∀ slab ∈ slabs, slab.localCoverage

instance (selected : TimeIndexedSelection) (slabs : List Slab) : Decidable (TimeIndexedValid selected slabs) :=
  decidable_of_iff
    (orderedClock selected.clock slabs ∧ slabs.map Slab.domainAreaTime = selected.domainAreas ∧
      (∀ slab ∈ slabs, slab.localCoverage))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.clock, h.measured, h.coverage⟩⟩

structure CheckedTimeIndexed (limits : Limits) (bits : Nat)
    (selected : TimeIndexedSelection) (raw : List UInt8) where
  slabs : List Slab
  decoded : decodeBytes (decodeTimeIndexed bits selected.clock) raw limits = some slabs
  sound : TimeIndexedValid selected slabs

def checkTimeIndexed (limits : Limits) (bits : Nat) (selected : TimeIndexedSelection) (raw : List UInt8) :
    Option (CheckedTimeIndexed limits bits selected raw) :=
  match decoded : decodeBytes (decodeTimeIndexed bits selected.clock) raw limits with
  | none => none
  | some slabs => if h : TimeIndexedValid selected slabs then some ⟨slabs, decoded, h⟩ else none

theorem CheckedTimeIndexed.local_coverage {limits bits selected raw}
    (result : CheckedTimeIndexed limits bits selected raw) {slab : Slab} (member : slab ∈ result.slabs) :
    slab.localCoverage :=
  result.sound.coverage slab member

theorem CheckedTimeIndexed.ordered_measurements {limits bits selected raw}
    (result : CheckedTimeIndexed limits bits selected raw) :
    orderedClock selected.clock result.slabs ∧ result.slabs.map Slab.domainAreaTime = selected.domainAreas :=
  ⟨result.sound.clock, result.sound.measured⟩

theorem CheckedTimeIndexed.original {limits bits selected raw}
    (result : CheckedTimeIndexed limits bits selected raw) :
    ∃ value, Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value ∧
      decodeTimeIndexed bits selected.clock value = some result.slabs :=
  decodeBytes_sound result.decoded

theorem decideTimeIndexed {limits bits selected raw}
    (result : {accepted : Bool // (checkTimeIndexed limits bits selected raw).isSome = accepted}) :
    if result.val then ∃ admission, checkTimeIndexed limits bits selected raw = some admission
    else checkTimeIndexed limits bits selected raw = none :=
  decideOption result

#print axioms Checked.balanced
#print axioms Checked.factorization
#print axioms Checked.original
#print axioms decideChecked
#print axioms CheckedTimeIndexed.local_coverage
#print axioms CheckedTimeIndexed.ordered_measurements
#print axioms CheckedTimeIndexed.original
#print axioms decideTimeIndexed

end GeoLean.Coupling.WaterCarbonSlabWeights
