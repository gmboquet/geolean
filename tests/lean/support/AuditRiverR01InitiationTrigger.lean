import GeoLean.RiverFormation.R01.InitiationTrigger
import Mathlib.Tactic.NormNum

open GeoLean.RiverFormation.R01.InitiationTrigger

example : affineContact 2 1 2 5 = 4 := by
  norm_num [affineContact]

example (drainage : Drainage 2) : drainage.weight 1 0 = 0 :=
  drainage.later _ _ (by decide)

#print axioms Drainage.discharge_routes
#print axioms Drainage.routes_unique
#print axioms Drainage.export_eq_runoff
#print axioms Drainage.discharge_enclosed
#print axioms Drainage.discharge_nonnegative
#print axioms excessPower_mono
#print axioms workAt_enclosed
#print axioms workAt_append
#print axioms workAt_continuous
#print axioms affineContact_spec
#print axioms threshold_excluded
#print axioms firstContact_enclosed
