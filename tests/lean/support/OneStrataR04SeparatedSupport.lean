import GeoLean.OneStrata.R04.SeparatedSupport

/-! Two exact toy chronology cells with different event-age functions.
Each selected point comes from the registered weight list, and the ages
are separated by exactly the registered lower threshold. -/
namespace GeoLean.OneStrataR04SupportFixture

open GeoLean.OneStrata.R04.SeparatedSupport

def selected : Scope := ⟨"deposition-event", 15, true⟩
def firstCell : OriginalCell := ⟨"gradual", "deposition-event", 4, [(0, 0), (2, 2)], ⟨100, 2⟩⟩
def secondCell : OriginalCell := ⟨"pulsed", "deposition-event", 7, [(2, 2), (4, 4)], ⟨110, 2⟩⟩

def left : Witness := ⟨"gradual", 4, [1 / 2, 1 / 2], ⟨1 / 4, 1 / 2⟩, true⟩
def right : Witness := ⟨"pulsed", 7, [1 / 4, 3 / 4], ⟨1 / 8, 1 / 4⟩, true⟩

def expected : PairReport := ⟨(1, 1), (7 / 2, 7 / 2), 102, 117⟩

theorem exact_separated_pair :
    checkPair selected firstCell secondCell left right = some expected := by decide +kernel

theorem same_event_two_distinct_feasible_ages :
    (expected.leftPoint ∈ convexHull ℚ {vertex | vertex ∈ firstCell.vertices} ∧
     expected.rightPoint ∈ convexHull ℚ {vertex | vertex ∈ secondCell.vertices}) ∧
    expected.leftAge ≠ expected.rightAge := by
  obtain ⟨_, _, memberships, _, _, _, _, _, distinctAges⟩ := checkedNonunique exact_separated_pair
  exact ⟨memberships, distinctAges⟩

theorem exact_adopted_boundary : |expected.leftAge - expected.rightAge| = 15 := by
  decide +kernel

#print axioms exact_separated_pair
#print axioms same_event_two_distinct_feasible_ages
#print axioms exact_adopted_boundary

end GeoLean.OneStrataR04SupportFixture
