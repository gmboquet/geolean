import ChargeOrderFixture

namespace GeoLean.ChargeOrderFixture

open GeoLean.ReservoirFormation.R03.ChargeOrder

def changedFirst : Vertex :=
  { original.first with ages := { original.first.ages with sealAge := 74 } }

-- The altered report exactly recomputes with the new signed seal gap.
def altered : Selection :=
  { original with
    origins := { original.origins with
      jointVertices := ⟨"sha256:6fa275c32ee58614a23b86eccd98e436035bb5fc2c57ebb32f194503b15c1bed", 408⟩
      report := ⟨"sha256:af50c22fa99fdc3babe5f7212608152b7b14e53f95e0a3816383e9b45c46b49a", 412⟩
    }
    first := changedFirst
    report := summarize changedFirst original.last
  }

theorem late_seal_refused : (check original altered).isNone = true := by
  decide +kernel

theorem unchanged_charge_trap_and_coordinate :
    altered.first.coordinate = original.first.coordinate ∧
      altered.first.ages.chargeAge = original.first.ages.chargeAge ∧
      altered.first.ages.trapAge = original.first.ages.trapAge ∧ altered.last = original.last ∧
      altered.report = summarize altered.first altered.last ∧
      altered.report.trapGap = original.report.trapGap ∧ altered.report.sealGap = ⟨-1, 20⟩ := by
  decide +kernel

theorem seal_younger_than_charge_refused_on_reselection :
    altered.first.ages.sealAge < altered.first.ages.chargeAge ∧ ¬ altered.first.ages.Ordered ∧
      (check altered altered).isNone = true := by
  decide +kernel

#print axioms late_seal_refused
#print axioms unchanged_charge_trap_and_coordinate
#print axioms seal_younger_than_charge_refused_on_reselection

end GeoLean.ChargeOrderFixture
