import GeoLean.OneStrata.R03.PriorContradiction
import GeoLean.OneStrata.R03.PriorProjection
import GeoLean.OneStrata.R03.PooledBlocks

/-! Reconstruct each feasible R03 ablation from the selected original
section, registered chart, weights and prior. The grouped optimum is
conditional on those selections and does not itself establish field accuracy. -/
namespace GeoLean.OneStrata.R03.PriorFeasible

open GeoLean.Wire
open GeoLean.Proof.OneStrataUseSource (CheckedSection Interval Position Request)
open GeoLean.Proof.OneStrataRegisteredChart (Chart literalAt)
open PriorContradiction (AblationRequest Originals CheckedInputs CheckedEnvelope EnvelopeFields ablationFields? ablationLimits
  bindInputs calendarDomain effective roster?)
open PriorProjection (Group Row Feasible costChange squaredChange)
open PooledBlocks (position?)

inductive Variant where
  | independentMonotone
  | priorConstrained
  | priorOnly
  deriving DecidableEq

def Variant.wireName : Variant → String
  | .independentMonotone => "independent_monotone"
  | .priorConstrained => "prior_constrained"
  | .priorOnly => "prior_only"

structure WeightedPoint where
  position : Nat
  depth : ℚ
  weight : ℚ
  target : ℚ
  band : Interval

def point? (variant : Variant) (request : AblationRequest) (domain : Interval)
    (windows : List (Nat × Interval)) (source : Position) : Option WeightedPoint := do
  let weight ← request.weights.lookup source.index
  let selected := effective request.chart domain
    (if variant = .independentMonotone then [] else windows) source
  let target := if variant = .priorOnly then (selected.band.lower + selected.band.upper) / 2
    else request.chart.calendarAge source.rawAge
  return ⟨source.index, selected.depth, weight, target, selected.band⟩

structure DepthGroup where
  first : WeightedPoint
  rest : List WeightedPoint

def DepthGroup.members (group : DepthGroup) : List WeightedPoint :=
  group.first :: group.rest

def DepthGroup.lowerOwner (group : DepthGroup) : WeightedPoint :=
  group.rest.foldl (fun left right => if left.band.lower < right.band.lower then right else left)
    group.first

def DepthGroup.upperOwner (group : DepthGroup) : WeightedPoint :=
  group.rest.foldl (fun left right => if right.band.upper < left.band.upper then right else left)
    group.first

def DepthGroup.moments (group : DepthGroup) : Group :=
  ⟨group.first.depth, (group.members.map WeightedPoint.weight).sum,
    (group.members.map fun point => point.weight * point.target).sum,
    group.lowerOwner.band.lower, group.upperOwner.band.upper⟩

private def pointLoss (age : ℚ) (point : WeightedPoint) : ℚ :=
  point.weight * (age - point.target) ^ 2

def DepthGroup.loss (group : DepthGroup) (age : ℚ) : ℚ :=
  (group.members.map (pointLoss age)).sum

private theorem loss_expansion (points : List WeightedPoint) (age : ℚ) :
    (points.map (pointLoss age)).sum =
      (points.map WeightedPoint.weight).sum * age ^ 2 -
        2 * (points.map fun point => point.weight * point.target).sum * age +
        (points.map fun point => point.weight * point.target ^ 2).sum := by
  induction points with
  | nil => simp
  | cons point rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    unfold pointLoss
    ring

/-- The grouped quadratic and the exact sum of original point losses have
the same difference for any two ages at a coincident depth. -/
theorem DepthGroup.loss_difference (group : DepthGroup) (age reference : ℚ) :
    group.loss age - group.loss reference =
      group.moments.quadratic age - group.moments.quadratic reference := by
  unfold DepthGroup.loss
  rw [loss_expansion group.members age, loss_expansion group.members reference]
  simp only [Group.quadratic, moments]
  ring

private def collect (groups : List DepthGroup) (point : WeightedPoint) : List DepthGroup :=
  match groups with
  | group :: rest =>
    if group.first.depth = point.depth then { group with rest := point :: group.rest } :: rest
    else ⟨point, []⟩ :: groups
  | [] => [⟨point, []⟩]

/-- Retain original position order within each coincident depth so the first
position attaining a bound is the one cited by the producer. -/
def groups? (variant : Variant) (request : AblationRequest) (domain : Interval)
    (windows : List (Nat × Interval)) (positions : List Position) : Option (List DepthGroup) := do
  let points ← positions.mapM (point? variant request (calendarDomain request.chart domain) windows)
  let ordered := points.mergeSort fun left right =>
    decide (left.depth < right.depth ∨ (left.depth = right.depth ∧ left.position ≤ right.position))
  return ((ordered.foldl collect []).map fun group => { group with rest := group.rest.reverse }).reverse

structure Constraint where
  position : Nat
  multiplier : ℚ

structure CertificateRow where
  positions : List Nat
  depth : ℚ
  gradientHalf : ℚ
  outgoing : ℚ
  lower : Constraint
  upper : Constraint

private def constraint? (value : Value) : Option Constraint := do
  let fields ← Fields.object? ["position", "multiplier"] value
  return ⟨← fields.lookup "position" >>= position?, ← fields.lookup "multiplier" >>= Fields.rational? 8192⟩

private def row? (value : Value) : Option CertificateRow := do
  let fields ← Fields.object? ["positions", "depth_m", "gradient_half", "next_depth_multiplier",
    "lower_constraint", "upper_constraint"] value
  let positions ← fields.lookup "positions" >>= Fields.array? position?
  return ⟨positions, ← fields.lookup "depth_m" >>= Fields.rational? 8192,
    ← fields.lookup "gradient_half" >>= Fields.rational? 8192,
    ← fields.lookup "next_depth_multiplier" >>= Fields.rational? 8192,
    ← fields.lookup "lower_constraint" >>= constraint?, ← fields.lookup "upper_constraint" >>= constraint?⟩

structure Published where
  order : List Nat
  ages : List (Nat × ℚ)
  loss : ℚ
  certificate : List CertificateRow
  blocks : List PooledBlocks.Block

def published? (variant : Variant) : EnvelopeFields → Option Published := fun (envelope, ablation) => do
  let order ← envelope.lookup "ordered_positions" >>= Fields.array? position?
  let fields ← ablation.lookup variant.wireName >>= Fields.object? ["status", "contradiction",
    "ages_bp_years", "blocks", "weighted_squared_loss_bp_years2", "optimality_certificate"]
  literalAt fields "status" "EXACT_PROJECTION"
  let .null ← fields.lookup "contradiction" | none
  return ⟨order, ← fields.lookup "ages_bp_years" >>= roster? (Fields.rational? 8192),
    ← fields.lookup "weighted_squared_loss_bp_years2" >>= Fields.rational? 8192,
    ← fields.lookup "optimality_certificate" >>= Fields.array? row?,
    ← fields.lookup "blocks" >>= Fields.array? PooledBlocks.block?⟩

/-- Decode the selected projection's certificate and pooled display. -/
def report? (variant : Variant) (requestPin priorPin sectionRequestPin : String) (producer : Request)
    (chart : Chart) (domain : Interval) (value : Value) : Option Published :=
  ablationFields? requestPin priorPin sectionRequestPin producer chart domain value >>= published? variant

private def attachRow (ages : List (Nat × ℚ)) (group : DepthGroup) (certificate : CertificateRow) :
    Option Row := do
  let fitted ← ages.lookup group.first.position
  guard (group.members.all fun point => ages.lookup point.position == some fitted)
  guard (certificate.positions == group.members.map WeightedPoint.position &&
    certificate.depth == group.first.depth && certificate.lower.position == group.lowerOwner.position &&
    certificate.upper.position == group.upperOwner.position)
  return ⟨group.moments, fitted, certificate.gradientHalf, certificate.outgoing,
    certificate.lower.multiplier, certificate.upper.multiplier⟩

def projection? (groups : List DepthGroup) (published : Published) : Option (List Row) := do
  let order := groups.flatMap fun group => group.members.map WeightedPoint.position
  guard (order = published.order ∧ List.Perm (published.ages.map Prod.fst) order)
  guard (groups.length = published.certificate.length)
  let rows ← List.zipWithM (attachRow published.ages) groups published.certificate
  let loss := (groups.zip rows).foldl (fun total (group, row) => total + group.loss row.fitted) 0
  guard (loss = published.loss)
  return rows

def blockPieces (groups : List DepthGroup) (rows : List Row) : List PooledBlocks.Piece :=
  (groups.zip rows).map fun (group, row) => ⟨group.members.map WeightedPoint.position, row.fitted, group.moments⟩

structure Checked {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits)
    (original : Originals) (variant : Variant) where
  inputs : CheckedInputs producer original
  groups : List DepthGroup
  published : Published
  rows : List Row
  groupsRead : groups? variant inputs.ablation producer.producer.domain inputs.windows
    producer.observed.positions = some groups
  reportRead : Fields.decodeBytes (report? variant original.requestPin inputs.ablation.prior selected
    producer.target inputs.ablation.chart (calendarDomain inputs.ablation.chart producer.producer.domain))
    original.report ablationLimits = some published
  projectionRead : projection? groups published = some rows
  accepts : PriorProjection.accepts (groups.map DepthGroup.moments) rows = true
  blocks : PooledBlocks.Checked (blockPieces groups rows) published.blocks

def checkEnvelope {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits)
    {original : Originals} {inputs : CheckedInputs producer original}
    (envelope : CheckedEnvelope inputs) (variant : Variant) : Option (Checked producer original variant) := do
  let ⟨published, reportRead⟩ ← envelope.select (published? variant)
  let ⟨groups, groupsRead⟩ ←
    (groups? variant inputs.ablation producer.producer.domain inputs.windows producer.observed.positions).attach
  let ⟨rows, projectionRead⟩ ← (projection? groups published).attach
  if accepts : PriorProjection.accepts (groups.map DepthGroup.moments) rows = true then
    let blocks ← PooledBlocks.check (blockPieces groups rows) published.blocks
    return ⟨inputs, groups, published, rows, groupsRead, reportRead, projectionRead, accepts, blocks⟩
  else none

def check {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits)
    (original : Originals) (variant : Variant) : Option (Checked producer original variant) := do
  let inputs ← bindInputs producer original
  let envelope ← inputs.readEnvelope
  checkEnvelope producer envelope variant

/-- Every grouped feasible competitor has at least its weighted square
distance in extra objective value on the moments reconstructed from the originals. -/
theorem Checked.optimal {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits}
    {original : Originals} {variant : Variant} (checked : Checked producer original variant) :
    checked.rows.map Row.group = checked.groups.map DepthGroup.moments ∧
      Feasible checked.rows (checked.rows.map Row.fitted) ∧
      ∀ ages, Feasible checked.rows ages →
        0 ≤ squaredChange checked.rows ages ∧ squaredChange checked.rows ages ≤ costChange checked.rows ages :=
  PriorProjection.checkedOptimal checked.accepts

/-- The original reported blocks are exactly described by a partition of
the checked, consecutive original depth groups and their certified ages. -/
theorem Checked.pooled_blocks {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits}
    {original : Originals} {variant : Variant} (checked : Checked producer original variant) :
    checked.blocks.partition.flatten = blockPieces checked.groups checked.rows ∧
      checked.blocks.partition.mapM PooledBlocks.describe = some checked.published.blocks :=
  ⟨checked.blocks.covers, checked.blocks.displays⟩

#print axioms Checked.optimal
#print axioms Checked.pooled_blocks
#print axioms DepthGroup.loss_difference

end GeoLean.OneStrata.R03.PriorFeasible
