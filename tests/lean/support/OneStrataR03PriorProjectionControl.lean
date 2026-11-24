import OneStrataR03PriorProjection

/-! Changing only the first lower-bound multiplier keeps the original
groups, fitted ages, and monotone edge. Its half-gradient stationarity
residual becomes 1/2 at the first depth. -/
namespace GeoLean.OneStrataR03PriorControl

open GeoLean.OneStrata.R03.PriorProjection GeoLean.OneStrataR03PriorFixture

def changedInitial : Row := { initial with lowerMultiplier := 1 }
def changedRows : List Row := [changedInitial, terminal]

theorem original_groups_and_ages_retained :
    changedRows.map Row.group = original ∧ changedRows.map Row.fitted = rows.map Row.fitted ∧
      changedInitial.gradientHalf + changedInitial.outgoing - changedInitial.lowerMultiplier +
        changedInitial.upperMultiplier = 1 / 2 := by decide +kernel

theorem changed_multiplier_refused : accepts original changedRows = false := by decide +kernel

#print axioms original_groups_and_ages_retained
#print axioms changed_multiplier_refused

end GeoLean.OneStrataR03PriorControl
