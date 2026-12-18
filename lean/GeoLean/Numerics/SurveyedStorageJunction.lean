import GeoLean.Numerics.PairedApertureCorrection
import Mathlib.Tactic

/-!
# Storage junctions with shared terminal fluxes

An admitted port has one outward measure from its surveyed storage node into
its reach. Its flux data are extensive over the same aperture and time slab.
Cartesian vectors at different sites use common physical axes, so the origin
of a node's coordinates has no effect on linear momentum. Survey admission,
constitutive flux laws, and any external forcing are separate hypotheses.
-/

namespace GeoLean.Numerics.SurveyedStorageJunction

open scoped BigOperators
open PlanarTurn (Plane)
open PairedApertureCorrection (Inventory apertureImpulses aperture_pair_conservation)
open SurveyedPolygonHydrostatics
  (outwardMeasure closed_polygon_normal_measure section_wall_pressure_balance
    restDepth reconstructedDepth hydrostatic_face_at_rest)
open WetBedProjection (pressure)

inductive ReachTerminal
  | left
  | right

/-- Native terminal order places the node before a left terminal and after
a right terminal. Apply this sign to every oriented shared flux and measure. -/
def ReachTerminal.sign : ReachTerminal → ℝ
  | .left => 1
  | .right => -1

structure PortImpulse where
  water : ℝ
  commonMomentum : Plane
  outward : Plane
  nodeCorrection : ℝ
  reachCorrection : ℝ

/-- Order the pair as the two sides of the reach terminal face. Both
own-side corrections stay attached to their physical cells. -/
noncomputable def orderedImpulses (terminal : ReachTerminal) (port : PortImpulse) :
    Inventory × Inventory :=
  let water := terminal.sign * port.water
  let common := terminal.sign • port.commonMomentum
  let measure := terminal.sign • port.outward
  match terminal with
  | .left => apertureImpulses water common measure port.nodeCorrection port.reachCorrection
  | .right => apertureImpulses water common measure port.reachCorrection port.nodeCorrection

noncomputable def nodePort (terminal : ReachTerminal) (port : PortImpulse) : Inventory :=
  match terminal with
  | .left => (orderedImpulses terminal port).1
  | .right => (orderedImpulses terminal port).2

noncomputable def reachPort (terminal : ReachTerminal) (port : PortImpulse) : Inventory :=
  match terminal with
  | .left => (orderedImpulses terminal port).2
  | .right => (orderedImpulses terminal port).1

/-- Both native terminal orderings produce the same water and Cartesian
momentum contributions on their corresponding physical sides. -/
theorem terminal_impulses_canonical (terminal : ReachTerminal) (port : PortImpulse) :
    nodePort terminal port =
      (-port.water, -(port.commonMomentum + port.nodeCorrection • port.outward)) ∧
    reachPort terminal port =
      (port.water, port.commonMomentum + port.reachCorrection • port.outward) := by
  cases terminal
  · simp [nodePort, reachPort, orderedImpulses, ReachTerminal.sign, apertureImpulses]
  · simp only [nodePort, reachPort, orderedImpulses, ReachTerminal.sign, apertureImpulses,
      neg_one_mul, neg_one_smul, smul_neg, neg_neg]
    constructor <;> apply Prod.ext <;> dsimp only <;> abel

noncomputable def bedReaction (port : PortImpulse) : Inventory :=
  (0, (port.reachCorrection - port.nodeCorrection) • port.outward)

theorem port_pair_balance (terminal : ReachTerminal) (port : PortImpulse) :
    reachPort terminal port + nodePort terminal port = bedReaction port := by
  have canonical := terminal_impulses_canonical terminal port
  rw [canonical.1, canonical.2, add_comm]
  exact aperture_pair_conservation port.water port.commonMomentum port.outward
    port.nodeCorrection port.reachCorrection

/-- Sum over a finite graph. Each admitted port belongs to one reach and one
storage node. Parallel ports and two terminals of a reach touching the same
node are covered. The shared impulses cancel while the bed reactions and
the separately prescribed physical contributions are retained. -/
theorem finite_graph_inventory_balance {Port Node Reach : Type*}
    [DecidableEq Node] [DecidableEq Reach]
    (ports : Finset Port) (nodes : Finset Node) (reaches : Finset Reach)
    (nodeOf : Port → Node) (reachOf : Port → Reach)
    (terminal : Port → ReachTerminal) (impulse : Port → PortImpulse)
    (reachOpening reachClosing reachExternal : Reach → Inventory)
    (nodeOpening nodeClosing nodeExterior nodeOutlet nodeExternal nodeDrag : Node → Inventory)
    (nodeIncluded : ∀ p ∈ ports, nodeOf p ∈ nodes)
    (reachIncluded : ∀ p ∈ ports, reachOf p ∈ reaches)
    (reachUpdate : ∀ r ∈ reaches, reachClosing r = reachOpening r + reachExternal r +
      (∑ p ∈ ports.filter (fun p => reachOf p = r), reachPort (terminal p) (impulse p)))
    (nodeUpdate : ∀ n ∈ nodes, nodeClosing n = nodeOpening n + nodeExterior n +
      nodeOutlet n + nodeExternal n + nodeDrag n +
      (∑ p ∈ ports.filter (fun p => nodeOf p = n), nodePort (terminal p) (impulse p))) :
    (∑ r ∈ reaches, reachClosing r) + (∑ n ∈ nodes, nodeClosing n) =
      ((∑ r ∈ reaches, (reachOpening r + reachExternal r)) +
       (∑ n ∈ nodes, (nodeOpening n + nodeExterior n + nodeOutlet n + nodeExternal n + nodeDrag n))) +
      (∑ p ∈ ports, bedReaction (impulse p)) := by
  let reachImpulse := fun p => reachPort (terminal p) (impulse p)
  let nodeImpulse := fun p => nodePort (terminal p) (impulse p)
  have reachSum : (∑ r ∈ reaches, reachClosing r) =
      (∑ r ∈ reaches, (reachOpening r + reachExternal r)) + (∑ p ∈ ports, reachImpulse p) := by
    rw [Finset.sum_congr rfl reachUpdate, Finset.sum_add_distrib]
    rw [Finset.sum_fiberwise_of_maps_to reachIncluded reachImpulse]
  have nodeSum : (∑ n ∈ nodes, nodeClosing n) =
      (∑ n ∈ nodes, (nodeOpening n + nodeExterior n + nodeOutlet n + nodeExternal n + nodeDrag n)) +
      (∑ p ∈ ports, nodeImpulse p) := by
    rw [Finset.sum_congr rfl nodeUpdate, Finset.sum_add_distrib]
    rw [Finset.sum_fiberwise_of_maps_to nodeIncluded nodeImpulse]
  have paired : (∑ p ∈ ports, reachImpulse p) + (∑ p ∈ ports, nodeImpulse p) =
      (∑ p ∈ ports, bedReaction (impulse p)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun p _ => port_pair_balance (terminal p) (impulse p))
  rw [reachSum, nodeSum, ← paired]
  abel

/-- At equal stage and zero velocity the shared flux is the centered lifted
pressure plus the dissipative water term. Width and duration are accounted
for by the supplied extensive factors. -/
noncomputable def restingPort (gravity stage nodeBed reachBed speed waterScale : ℝ)
    (measure : Plane) : PortImpulse :=
  let crest := max nodeBed reachBed
  let nodeDepth := restDepth stage nodeBed
  let reachDepth := restDepth stage reachBed
  let nodeLifted := reconstructedDepth nodeDepth nodeBed crest
  let reachLifted := reconstructedDepth reachDepth reachBed crest
  let nodeFace := pressure gravity nodeLifted
  let reachFace := pressure gravity reachLifted
  ⟨waterScale * (speed * (nodeLifted - reachLifted) / 2),
    ((nodeFace + reachFace) / 2) • measure, measure,
    pressure gravity nodeDepth - nodeFace, pressure gravity reachDepth - reachFace⟩

/-- The node receives its own resting pressure with inward sign, including
when the node or the reach bed clips the reconstructed depth at vacuum. -/
theorem resting_node_port_eq_wall (terminal : ReachTerminal)
    (gravity stage nodeBed reachBed speed waterScale : ℝ) (measure : Plane) :
    nodePort terminal (restingPort gravity stage nodeBed reachBed speed waterScale measure) =
      (0, -(pressure gravity (restDepth stage nodeBed) • measure)) := by
  rw [(terminal_impulses_canonical terminal
    (restingPort gravity stage nodeBed reachBed speed waterScale measure)).1]
  let crest := max nodeBed reachBed
  let nodeLifted := reconstructedDepth (restDepth stage nodeBed) nodeBed crest
  let reachLifted := reconstructedDepth (restDepth stage reachBed) reachBed crest
  have rest := hydrostatic_face_at_rest gravity stage nodeBed reachBed speed
  apply Prod.ext
  · change -(waterScale * (speed * (nodeLifted - reachLifted) / 2)) = 0
    rw [show speed * (nodeLifted - reachLifted) / 2 = 0 from rest.1, mul_zero, neg_zero]
  · change -(((pressure gravity nodeLifted + pressure gravity reachLifted) / 2) • measure +
        (pressure gravity (restDepth stage nodeBed) - pressure gravity nodeLifted) • measure) = _
    rw [← add_smul]
    exact congrArg (fun side : ℝ × ℝ => -(side.1 • measure)) rest.2

/-- Terminal apertures and reflecting walls partition the complete surveyed
node boundary. When each terminal has the same resting stage, the combined
water and pressure impulse of the boundary is zero. -/
theorem resting_closed_node_balance (vertex : ℕ → Plane) (sides : ℕ)
    (closed : vertex sides = vertex 0) (ports walls : Finset ℕ)
    (separate : Disjoint ports walls) (complete : ports ∪ walls = Finset.range sides)
    (gravity stage nodeBed duration : ℝ) (reachBed speed waterScale : ℕ → ℝ)
    (terminal : ℕ → ReachTerminal) :
    (∑ edge ∈ ports, nodePort (terminal edge)
      (restingPort gravity stage nodeBed (reachBed edge) (speed edge) (waterScale edge)
        (duration • outwardMeasure vertex edge))) +
    (∑ edge ∈ walls, ((0 : ℝ),
      -(pressure gravity (restDepth stage nodeBed) • (duration • outwardMeasure vertex edge)))) = 0 := by
  let measure := fun edge => duration • outwardMeasure vertex edge
  let cellPressure := pressure gravity (restDepth stage nodeBed)
  have corrected : ∀ edge ∈ ports,
      nodePort (terminal edge)
        (restingPort gravity stage nodeBed (reachBed edge) (speed edge) (waterScale edge) (measure edge)) =
        (0, -(cellPressure • measure edge)) := by
    intro edge _
    exact resting_node_port_eq_wall (terminal edge) gravity stage nodeBed
      (reachBed edge) (speed edge) (waterScale edge) (measure edge)
  have closedMeasure : (∑ edge ∈ Finset.range sides, measure edge) = 0 := by
    change (∑ edge ∈ Finset.range sides, duration • outwardMeasure vertex edge) = 0
    rw [← Finset.smul_sum, closed_polygon_normal_measure vertex sides closed, smul_zero]
  have closedPressure := section_wall_pressure_balance (Finset.range sides) ports walls measure
    cellPressure separate complete closedMeasure
  rw [Finset.sum_congr rfl corrected]
  apply Prod.ext
  · simp [Prod.fst_add, Prod.fst_sum]
  · change ((∑ edge ∈ ports, ((0 : ℝ), -(cellPressure • measure edge))) +
        (∑ edge ∈ walls, ((0 : ℝ), -(cellPressure • measure edge)))).2 = 0
    simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_neg_distrib]
    rw [← neg_add, closedPressure, neg_zero]

/-- Fund the cumulative donor debits of all arms at a node, plus other gross
withdrawals, from the opening stock. Credit opposing donors and independent
arrivals after checking this funding. -/
theorem summed_node_donor_budget {Port : Type*} (arms : Finset Port)
    (fromNode fromReach : Port → ℝ) (opening otherDebit otherArrival : ℝ)
    (covered : otherDebit + (∑ p ∈ arms, fromNode p) ≤ opening)
    (otherArrivalNonnegative : 0 ≤ otherArrival)
    (reachDonorNonnegative : ∀ p ∈ arms, 0 ≤ fromReach p) :
    0 ≤ opening - (otherDebit + (∑ p ∈ arms, fromNode p)) ∧
      0 ≤ opening - otherDebit + otherArrival - (∑ p ∈ arms, (fromNode p - fromReach p)) := by
  have arrival : 0 ≤ otherArrival + (∑ p ∈ arms, fromReach p) :=
    add_nonneg otherArrivalNonnegative (Finset.sum_nonneg reachDonorNonnegative)
  have funded := CartesianJunctionBalance.gross_debit_before_arrivals covered arrival
  refine ⟨funded.1, ?_⟩
  rw [Finset.sum_sub_distrib]
  linarith only [funded.2]

#print axioms terminal_impulses_canonical
#print axioms port_pair_balance
#print axioms finite_graph_inventory_balance
#print axioms resting_node_port_eq_wall
#print axioms resting_closed_node_balance
#print axioms summed_node_donor_budget

end GeoLean.Numerics.SurveyedStorageJunction
