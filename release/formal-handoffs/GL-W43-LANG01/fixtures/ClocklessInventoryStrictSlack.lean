import GeoLean.Validation.StrictBalanceFeasibility

namespace ClocklessInventoryStrictSlack

open GeoLean.Validation.StrictBalanceFeasibility

abbrev Inventory := ℝ × ℝ × ℝ

def totalUpper : Row Inventory := ⟨fun x => x.1 + x.2.1, 6, false⟩
def totalLower : Row Inventory := ⟨fun x => -(x.1 + x.2.1), -6, false⟩
def differenceUpper : Row Inventory := ⟨fun x => x.1 - x.2.1, 2, false⟩
def differenceLower : Row Inventory := ⟨fun x => -(x.1 - x.2.1), -2, false⟩
noncomputable def rateUpper : Row Inventory := ⟨fun x => x.2.2 - (x.1 - x.2.1) / 2, 0, false⟩
noncomputable def rateLower : Row Inventory := ⟨fun x => -x.2.2 + (x.1 - x.2.1) / 2, 0, false⟩
def surfaceCap (strict : Bool) : Row Inventory := ⟨Prod.fst, 4, strict⟩

noncomputable def rows (strict : Bool) : List (Row Inventory) :=
  [totalUpper, totalLower, differenceUpper, differenceLower, rateUpper, rateLower, surfaceCap strict]

theorem closed_fixture : Holds (rows false) (4, 2, 1) := by
  norm_num [Holds, rows, Row.Holds, totalUpper, totalLower, differenceUpper, differenceLower, rateUpper,
    rateLower, surfaceCap]

theorem zero_slack_ceiling (state : Inventory) (slack : ℝ) (relax : ClosedRelaxation (rows true) state slack) :
    slack ≤ 0 := by
  have a : -(state.1 + state.2.1) ≤ -6 := by
    simpa [Row.WithSlack, totalLower] using relax.2.2 totalLower (by simp [rows])
  have b : -(state.1 - state.2.1) ≤ -2 := by
    simpa [Row.WithSlack, differenceLower] using relax.2.2 differenceLower (by simp [rows])
  have c : state.1 + slack ≤ 4 := by
    simpa [Row.WithSlack, surfaceCap] using relax.2.2 (surfaceCap true) (by simp [rows])
  linarith only [a, b, c]

theorem strict_fixture_infeasible : ¬ ∃ state, Holds (rows true) state :=
  infeasible_of_nonpositive_slack (rows true) zero_slack_ceiling

#print axioms closed_fixture
#print axioms zero_slack_ceiling
#print axioms strict_fixture_infeasible

end ClocklessInventoryStrictSlack
