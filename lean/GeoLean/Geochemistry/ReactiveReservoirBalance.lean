import GeoLean.Continuum.OrientedMeshConservation
import GeoLean.Continuum.SpeciesReactionInvariant

/-!
# Reaction and transport budgets in porous reservoirs

The species roster includes every mobile, adsorbed and mineral carrier of
the chosen component. Each internal face has one shared flux per species.
Chemical and interphase transfers conserve the supplied component weight.
External inflow and outflow remain in the total. These statements apply to
an exact discrete balance and make no solver convergence assumption.
-/

namespace GeoLean.Geochemistry.ReactiveReservoirBalance

open Finset
open GeoLean.Continuum.OrientedMeshConservation
open GeoLean.Continuum.SpeciesReactionInvariant

variable {Cell Edge Species Reaction : Type} [Fintype Cell] [Fintype Edge]
  [Fintype Species] [Fintype Reaction] [DecidableEq Cell]

/-- Species amounts are extensive cell inventories. Rates and boundary
    inputs use the same amount basis per unit time. -/
theorem global_component_balance (mesh : Mesh Cell Edge) (weight : Species → ℚ)
    (stoich : Reaction → Species → ℚ) (rate : Cell → Reaction → ℚ)
    (flux : Species → Edge → ℚ) (before after boundaryIn boundaryOut : Cell → Species → ℚ)
    (duration : ℚ) (conserved : ∀ j, ∑ i, weight i * stoich j i = 0)
    (localBalance : ∀ cell i, after cell i = afterStep mesh (flux i)
      (fun c => before c i) (fun c => ∑ j, stoich j i * rate c j)
      (fun c => boundaryIn c i) (fun c => boundaryOut c i) duration cell) :
    (∑ i, weight i * (∑ c, after c i)) =
      (∑ i, weight i * (∑ c, before c i)) + duration *
        ((∑ i, weight i * (∑ c, boundaryIn c i)) -
         (∑ i, weight i * (∑ c, boundaryOut c i))) := by
  have speciesBalance (i : Species) := global_inventory_from_local_balance mesh (flux i)
    (fun c => before c i) (fun c => after c i) (fun c => ∑ j, stoich j i * rate c j)
    (fun c => boundaryIn c i) (fun c => boundaryOut c i) duration
    (fun c => localBalance c i)
  have reactionCancels :
      (∑ i, weight i * (∑ c, ∑ j, stoich j i * rate c j)) = 0 := by
    calc
      _ = ∑ i, ∑ c, weight i * (∑ j, stoich j i * rate c j) :=
        sum_congr rfl fun _ _ => mul_sum _ _ _
      _ = ∑ c, ∑ i, weight i * (∑ j, stoich j i * rate c j) := sum_comm
      _ = 0 := sum_eq_zero fun c _ =>
        weighted_reaction_source_zero weight stoich (rate c) conserved
  calc
    _ = (∑ i, weight i * (∑ c, before c i)) +
        ∑ i, duration * (weight i * (∑ c, ∑ j, stoich j i * rate c j) +
          weight i * (∑ c, boundaryIn c i) - weight i * (∑ c, boundaryOut c i)) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [speciesBalance i]
        ring
    _ = _ := by
      rw [← mul_sum, sum_sub_distrib, sum_add_distrib, reactionCancels, zero_add]

/-- Pore fraction in a fixed bulk volume, using solid volume on that same
    support. Fluid saturation and fluid composition are separate quantities. -/
def poreFraction (bulk solid : ℚ) : ℚ :=
  1 - solid / bulk

/-- At fixed bulk volume and molar volumes, the balance of dissolved calcite
    and precipitated anhydrite determines the sign of the pore change. -/
theorem pore_loss_iff_cement_exceeds_dissolution
    (bulk initialSolid calciteVolume anhydriteVolume dissolved precipitated : ℚ)
    (positiveBulk : 0 < bulk) :
    poreFraction bulk (initialSolid - calciteVolume * dissolved + anhydriteVolume * precipitated) <
        poreFraction bulk initialSolid ↔
      calciteVolume * dissolved < anhydriteVolume * precipitated := by
  unfold poreFraction
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right positiveBulk]
  constructor <;> intro h <;> linarith

/-- Darcy flux follows the drop of hydraulic potential for a face of
    nonnegative transmissibility. The same potential and flux basis must be
    used on both sides of the face law. -/
theorem darcy_face_dissipation (transmissibility upstreamPotential downstreamPotential flux : ℚ)
    (nonnegative : 0 ≤ transmissibility)
    (darcy : flux = transmissibility * (upstreamPotential - downstreamPotential)) :
    0 ≤ flux * (upstreamPotential - downstreamPotential) := by
  rw [darcy, mul_assoc, ← sq]
  exact mul_nonneg nonnegative (sq_nonneg _)

namespace Xiao

/-- Initial bulk volume percentages in the two columns of Table 1,
    Xiao, Xu and Pruess, Energy Procedia 1 (2009), p. 1785.
    The last row in each list is the printed pore fraction in percent. -/
def siliciclasticInitialPct : List ℚ :=
  [40.6, 1.41, 1.35, 0.7, 13.86, 5.74, 4.8, 1.19, 0.35, 30]

def carbonateInitialPct : List ℚ :=
  [1.0, 1.5, 63.0, 0.6, 0.5, 1.2, 0.6, 1.6, 0, 30]

theorem printed_table_volume_closes :
    siliciclasticInitialPct.sum = 100 ∧ carbonateInitialPct.sum = 100 := by
  norm_num [siliciclasticInitialPct, carbonateInitialPct, List.sum_cons]

/-- Charge per formula unit for Table 1's smectite sheet and the supplied
    interlayer cation. The hydroxyl groups contribute two further oxygen and
    two hydrogen atoms in addition to the ten sheet oxygen atoms. -/
def smectiteCharge (interlayerCount interlayerValence : ℚ) : ℚ :=
  interlayerCount * interlayerValence + 2 * 0.26 + 3 * 1.77 + 4 * 3.97 - 2 * 12 + 2

/-- The printed Ca-smectite row specifies Na at occupancy 0.145.
    The charge test uses Na⁺ and Ca²⁺ valences at that same occupancy. -/
theorem printed_calcium_smectite_charge :
    smectiteCharge 0.145 1 = -0.145 ∧ smectiteCharge 0.145 2 = 0 := by
  norm_num [smectiteCharge]

end Xiao

#print axioms global_component_balance
#print axioms pore_loss_iff_cement_exceeds_dissolution
#print axioms darcy_face_dissipation
#print axioms Xiao.printed_table_volume_closes
#print axioms Xiao.printed_calcium_smectite_charge

end GeoLean.Geochemistry.ReactiveReservoirBalance
