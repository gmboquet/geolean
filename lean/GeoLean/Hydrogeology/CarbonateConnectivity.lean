import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Logic.Relation

/-! # Connectivity of dolomite cells under porosity and anhydrite bounds -/

namespace GeoLean.Geochemistry.XiaoCarbonateDomains

/-- IPTC 11199, p. 7, Fig. 12. The criterion is specified *within dolomite*.
Porosity and anhydrite inputs are fractions on the same convention as the
paper. Face adjacency encodes the chosen model grid. -/
def sweetEdge {Cell : Type*} (adj : Cell → Cell → Prop)
    (dolomite : Cell → Prop) (porosity anhydrite : Cell → ℚ) (i j : Cell) : Prop :=
  adj i j ∧ (dolomite i ∧ 0.15 < porosity i ∧ anhydrite i < 0.05) ∧
    (dolomite j ∧ 0.15 < porosity j ∧ anhydrite j < 0.05)

/-- A path present at the conservative endpoints of cellwise enclosures
survives every interval-admissible porosity and anhydrite field. Connectivity
requires actual face-adjacent paths, including their endpoint cells. -/
theorem dolomite_path_from_enclosures {Cell : Type*} (adj : Cell → Cell → Prop)
    (dolomite : Cell → Prop) (porosity anhydrite porosityLower anhydriteUpper : Cell → ℚ)
    (pBound : ∀ c, porosityLower c ≤ porosity c)
    (aBound : ∀ c, anhydrite c ≤ anhydriteUpper c) {start finish : Cell}
    (path : Relation.TransGen (sweetEdge adj dolomite porosityLower anhydriteUpper)
      start finish) :
    Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) start finish := by
  apply Relation.TransGen.mono _ path
  intro i j h
  rcases h with ⟨adjacent, ⟨di, pi, ai⟩, dj, pj, aj⟩
  exact ⟨adjacent, ⟨di, lt_of_lt_of_le pi (pBound i), lt_of_le_of_lt (aBound i) ai⟩,
    dj, lt_of_lt_of_le pj (pBound j), lt_of_le_of_lt (aBound j) aj⟩

/-- Similarly a failed path search even with optimistic bounds rules out the
connection. An unresolved path between the two bounds requires narrower
cellwise estimates or direct data. -/
theorem dolomite_disconnection_from_enclosures {Cell : Type*} (adj : Cell → Cell → Prop)
    (dolomite : Cell → Prop) (porosity anhydrite porosityUpper anhydriteLower : Cell → ℚ)
    (pBound : ∀ c, porosity c ≤ porosityUpper c)
    (aBound : ∀ c, anhydriteLower c ≤ anhydrite c) {start finish : Cell}
    (cut : ¬ Relation.TransGen (sweetEdge adj dolomite porosityUpper anhydriteLower)
      start finish) :
    ¬ Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) start finish := by
  intro path
  exact cut (dolomite_path_from_enclosures adj dolomite porosityUpper anhydriteLower
    porosity anhydrite pBound aBound path)

#print axioms dolomite_path_from_enclosures
#print axioms dolomite_disconnection_from_enclosures

end GeoLean.Geochemistry.XiaoCarbonateDomains
