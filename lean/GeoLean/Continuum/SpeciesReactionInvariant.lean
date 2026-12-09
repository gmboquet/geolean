import Mathlib.Tactic

/-!
# Conserved quantities in a finite chemical reaction network

Species and reaction sets are finite. A paper supplies its stoichiometric
coefficients, reaction rates and weights (for example, elemental counts or
molar masses). If each reaction conserves the selected weight, the aggregate
reaction source is zero. Transport, external forcing, phase transfer and the
continuum limit are separate premises; this result does not infer a reaction
network from fundamental physics.
-/

namespace GeoLean.Continuum.SpeciesReactionInvariant

open Finset

variable {Species Reaction Scalar : Type*} [Fintype Species] [Fintype Reaction]
variable [CommRing Scalar]

/-- Each reaction contributes `stoich j i * rate j` to species `i`.
If the stoichiometric column has zero selected weighted sum, all reaction
terms cancel in the weighted total, regardless of the reaction rates. -/
theorem weighted_reaction_source_zero
    (weight : Species → Scalar) (stoich : Reaction → Species → Scalar)
    (rate : Reaction → Scalar)
    (conserved : ∀ j, ∑ i, weight i * stoich j i = 0) :
    ∑ i, weight i * (∑ j, stoich j i * rate j) = 0 := by
  calc
    ∑ i, weight i * (∑ j, stoich j i * rate j) =
        ∑ i, ∑ j, (weight i * stoich j i) * rate j := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ j, ∑ i, (weight i * stoich j i) * rate j := sum_comm
    _ = ∑ j, (∑ i, weight i * stoich j i) * rate j := by
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
    _ = 0 := by simp [conserved]

/-- A local species balance transfers to the selected conserved total. The
`external` terms remain visible: chemical reaction alone cancels, but an
external source or sink need not. Storage and divergence must have compatible
physical units supplied by the paper. -/
theorem weighted_local_species_balance
    (weight : Species → Scalar) (stoich : Reaction → Species → Scalar)
    (rate : Reaction → Scalar)
    (storage divergence external : Species → Scalar)
    (conserved : ∀ j, ∑ i, weight i * stoich j i = 0)
    (localLaw : ∀ i, storage i + divergence i =
      (∑ j, stoich j i * rate j) + external i) :
    (∑ i, weight i * storage i) +
      (∑ i, weight i * divergence i) =
        ∑ i, weight i * external i := by
  have h := weighted_reaction_source_zero weight stoich rate conserved
  calc
    (∑ i, weight i * storage i) +
        (∑ i, weight i * divergence i) =
          ∑ i, weight i * (storage i + divergence i) := by
            simp_rw [mul_add, sum_add_distrib]
    _ = ∑ i, weight i * ((∑ j, stoich j i * rate j) + external i) := by
      apply sum_congr rfl
      intro i _
      rw [localLaw i]
    _ = (∑ i, weight i * (∑ j, stoich j i * rate j)) +
        ∑ i, weight i * external i := by
      simp_rw [mul_add, sum_add_distrib]
    _ = ∑ i, weight i * external i := by rw [h, zero_add]

#print axioms weighted_reaction_source_zero
#print axioms weighted_local_species_balance

end GeoLean.Continuum.SpeciesReactionInvariant
