import Mathlib.Tactic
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

namespace GeoLean.Hydrogeology.CarbonateConnectivity

open GeoLean.Geochemistry.XiaoCarbonateDomains

abbrev Grid := Fin 25 × Fin 25 × Fin 50

/-- Every face step changes the horizontal cell index by at most one.
A full slab at the strict 15% porosity cutoff separates the corners,
even if all other cells are highly porous dolomite. -/
theorem slab_disconnects (adj : Grid → Grid → Prop)
    (forward : ∀ i j, adj i j → j.1.val ≤ i.1.val + 1)
    (dolomite : Grid → Prop) (porosity anhydrite : Grid → ℚ)
    (barrier : ∀ i : Grid, i.1.val = 12 → porosity i ≤ 0.15)
    {start finish : Grid} (west : start.1.val < 12) (east : 12 < finish.1.val) :
    ¬ Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) start finish := by
  have stays (i j : Grid) (h : i.1.val < 12)
      (edge : sweetEdge adj dolomite porosity anhydrite i j) : j.1.val < 12 := by
    have near := forward i j edge.1
    have avoid : j.1.val ≠ 12 := fun he => (not_lt.mpr (barrier j he)) edge.2.2.2.1
    omega
  intro path
  have left : finish.1.val < 12 := by
    clear east
    induction path with
    | single edge => exact stays _ _ west edge
    | tail _ edge ih => exact stays _ _ ih edge
  omega

/-- Conversely, a single face-adjacent row satisfying both strict
thresholds witnesses connectivity across all 25 columns. -/
theorem open_row (adj : Grid → Grid → Prop)
    (dolomite : Grid → Prop) (porosity anhydrite : Grid → ℚ)
    (row : Fin 25 → Grid) (column : ∀ x, (row x).1 = x)
    (link : ∀ i j : Fin 25, j.val = i.val+1 → adj (row i) (row j))
    (good : ∀ i, dolomite (row i) ∧ 0.15 < porosity (row i) ∧ anhydrite (row i) < 0.05) :
    (row 0).1 = 0 ∧ (row 24).1 = 24 ∧
    Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) (row 0) (row 24) := by
  have path (n : ℕ) (hn : n+1 < 25) :
      Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) (row 0) (row ⟨n+1,hn⟩) := by
    induction n with
    | zero => exact .single ⟨link _ _ rfl, good _, good _⟩
    | succ n ih =>
      exact .tail (ih (by omega)) ⟨link _ _ rfl, good _, good _⟩
  exact ⟨column _, column _, path 23 (by decide)⟩

end GeoLean.Hydrogeology.CarbonateConnectivity
