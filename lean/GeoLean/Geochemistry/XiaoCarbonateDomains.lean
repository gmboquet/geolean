import GeoLean.Geochemistry.XiaoReservoirInitialData
import Mathlib.Logic.Relation

/-! # Boundary and connectivity implications for isolated carbonate platforms -/

namespace GeoLean.Geochemistry.XiaoCarbonateDomains

/-- Xiao et al., IPTC 16579, p. 7, Fig. 10. The sharp static interface used
for comparison with the diffuse mixing zone has pressure continuity, a common
atmospheric pressure at both free surfaces, and two constant fluid densities.
Depth is measured down from sea level and head up from sea level. -/
theorem sharp_interface_from_hydrostatics
    (atmosphere g fresh salt head depth interfacePressure : ℝ)
    (gravity : 0 < g) (contrast : fresh < salt)
    (freshColumn : interfacePressure = atmosphere + fresh*g*(head+depth))
    (saltColumn : interfacePressure = atmosphere + salt*g*depth) :
    depth = fresh*head/(salt-fresh) := by
  have h : g * (depth * (salt-fresh) - fresh*head) = 0 := by
    linarith only [freshColumn, saltColumn]
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr contrast))).2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt gravity))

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

#print axioms sharp_interface_from_hydrostatics
#print axioms dolomite_path_from_enclosures
#print axioms dolomite_disconnection_from_enclosures

end GeoLean.Geochemistry.XiaoCarbonateDomains
