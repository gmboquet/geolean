import OneStrataR04SeparatedSupport

/-! Change just the second conditional fossil-event lower bound. The two
convex points and the exact age separation are preserved. -/
namespace GeoLean.OneStrataR04SupportControl

open GeoLean.OneStrata.R04.SeparatedSupport GeoLean.OneStrataR04SupportFixture

def changedRight : Witness := { right with fossilEventMass := { right.fossilEventMass with lower := 0 } }

theorem same_convex_witness_and_upper_mass :
    witnessPoint secondCell changedRight = some expected.rightPoint ∧
      changedRight.fossilEventMass.upper = right.fossilEventMass.upper ∧
      changedRight.fossilObservationsComplete = right.fossilObservationsComplete := by decide +kernel

theorem zero_probability_lower_bound_refused :
    checkPair selected firstCell secondCell left changedRight = none := by decide +kernel

#print axioms same_convex_witness_and_upper_mass
#print axioms zero_probability_lower_bound_refused

end GeoLean.OneStrataR04SupportControl
