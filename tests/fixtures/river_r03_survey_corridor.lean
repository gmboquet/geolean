import GeoLean.RiverFormation.R03.SurveyCorridor

namespace GeoLean.RiverFormation.R03.SurveyCorridor.Controls

open MigrationGate (Point interpolate)

/-- Both gates are crossed in order even though the selected route briefly reverses direction. -/
theorem shifted_backtracking_route :
    let path : List Point := [(-3/2, 1/2), (9/2, 0), (-1/2, -1), (23/2, 1/2)]
    (∀ p, PolylinePoint path p → InStripInterior 2 p) ∧
      ∃ p q, PolylineOrder path p q ∧ p.1 = 0 ∧ q.1 = 10 ∧
        InBand (-2, 2) p.2 ∧ InBand (-2, 2) q.2 := by
  dsimp only
  refine robust_same_polyline_crosses_gates (radius := 1/2) (first := (-2, 0)) (last := (12, 0))
    (middle := [(4, 1/2), (-1, -1/2)]) (actualMiddle := [(9/2, 0), (-1/2, -1)]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [WithinVertexError, abs_of_nonneg, abs_of_nonpos]
  · norm_num [WithinVertexError]
  · exact .cons (by norm_num [WithinVertexError])
      (.cons (by norm_num [WithinVertexError]) .nil)
  · norm_num
  · norm_num
  · norm_num
  · intro point member
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> norm_num

/-- This route's station box overlaps the gate, but its transverse box is above the strip. -/
theorem closed_gate_missed_above :
    ¬ ∃ u : ℚ, (0 ≤ u ∧ u ≤ 1) ∧ (interpolate (-1, 3) (1, 4) u).1 = 0 ∧
      InBand (-2, 2) (interpolate (-1, 3) (1, 4) u).2 := by
  refine excluded_gate_intersection (radius := 1/2) (a := (-1, 3)) (b := (1, 4)) ?_ ?_ ?_
  · norm_num [WithinVertexError]
  · norm_num [WithinVertexError]
  · exact Or.inr (Or.inr (by norm_num [expandedHull, min_def]))

/-- Transverse support alone cannot reach a gate beyond the expanded station bounds. -/
theorem closed_gate_missed_by_station :
    ¬ ∃ u : ℚ, (0 ≤ u ∧ u ≤ 1) ∧ (interpolate (1, 0) (2, 1) u).1 = 3 ∧
      InBand (-2, 2) (interpolate (1, 0) (2, 1) u).2 := by
  refine excluded_gate_intersection (radius := 1/2) (a := (1, 0)) (b := (2, 1)) ?_ ?_ ?_
  · norm_num [WithinVertexError]
  · norm_num [WithinVertexError]
  · exact Or.inl (Or.inr (by norm_num [expandedHull, max_def]))

/-- The signed cross coordinate can attain the full projected margin at a measured box corner. -/
theorem projected_corner_control :
    let nominal := project (2, -1) (3, -4) (7, 1)
    let actual := project (2, -1) (3, -4) (71/10, 11/10)
    WithinVertexError (7/10) nominal actual ∧ actual.2 - nominal.2 = 7/10 := by
  dsimp only
  have bound := project_vertex_error (2, -1) (3, -4)
    (nominal := (7, 1)) (actual := (71/10, 11/10)) (radius := 1/10)
    (by norm_num [WithinVertexError])
  constructor
  · norm_num [projectedMargin] at bound
    exact bound
  · norm_num [project]

end GeoLean.RiverFormation.R03.SurveyCorridor.Controls

#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.project_vertex_error
#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.segment_hulls
#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.excluded_gate_intersection
#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.polyline_ordered_stations
#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.robust_same_polyline_crosses_gates
#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.Controls.shifted_backtracking_route
#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.Controls.closed_gate_missed_above
#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.Controls.closed_gate_missed_by_station
#print axioms GeoLean.RiverFormation.R03.SurveyCorridor.Controls.projected_corner_control
