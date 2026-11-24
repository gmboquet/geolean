import SourceReservoirCharge

namespace GeoLean.SourceReservoirChargeFixture

open GeoLean.Coupling.SourceReservoirCharge

-- The charge event moves to the older side of the retained seal age.
def altered : Selection :=
  {original with ages := {original.ages with chargeAge := 86}}

theorem substituted_charge_age_refused : (check original altered).isNone = true := by
  decide +kernel

theorem charge_before_seal_is_invalid :
    ¬ altered.ages.Ordered ∧ (check altered altered).isNone = true := by
  decide +kernel

theorem material_values_unchanged :
    altered.support = original.support ∧ altered.sourceCarbon = 100 ∧
    (altered.oil.charge altered.sourceCarbon).retained = 8 ∧
    (altered.gas.charge altered.sourceCarbon).retained = 3 := by
  decide +kernel

#print axioms substituted_charge_age_refused
#print axioms charge_before_seal_is_invalid
#print axioms material_values_unchanged

end GeoLean.SourceReservoirChargeFixture
