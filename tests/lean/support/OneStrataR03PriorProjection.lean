import GeoLean.OneStrata.R03.PriorProjection

/-! Two distinct depth groups have raw weighted means 3 and 0. The first
group has adopted lower age 5/2, so the selected monotone vector binds both
the first prior boundary and the edge. -/
namespace GeoLean.OneStrataR03PriorFixture

open GeoLean.OneStrata.R03.PriorProjection

def shallow : Group := ⟨10, 2, 6, 5 / 2, 8⟩
def deep : Group := ⟨20, 1, 0, 0, 8⟩
def original : List Group := [shallow, deep]

def initial : Row := ⟨shallow, 5 / 2, -1, 5 / 2, 3 / 2, 0⟩
def terminal : Row := ⟨deep, 5 / 2, 5 / 2, 0, 0, 0⟩
def rows : List Row := [initial, terminal]

theorem original_active_certificate :
    accepts original rows = true ∧ rows.map Row.fitted = [5 / 2, 5 / 2] := by decide +kernel

theorem every_feasible_alternative_has_weighted_gap (ages : List ℚ)
    (allowed : Feasible rows ages) :
    0 ≤ squaredChange rows ages ∧ squaredChange rows ages ≤ costChange rows ages :=
  (checkedOptimal original_active_certificate.1).2.2 ages allowed

theorem exact_competitor_cost_and_gap :
    costChange rows [3, 3] = 9 / 4 ∧ squaredChange rows [3, 3] = 3 / 4 := by decide +kernel

#print axioms original_active_certificate
#print axioms every_feasible_alternative_has_weighted_gap
#print axioms exact_competitor_cost_and_gap

end GeoLean.OneStrataR03PriorFixture
