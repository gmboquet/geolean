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

#print axioms global_component_balance

end GeoLean.Geochemistry.ReactiveReservoirBalance
