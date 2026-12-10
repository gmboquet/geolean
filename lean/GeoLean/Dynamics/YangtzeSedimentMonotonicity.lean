import GeoLean.Dynamics.YangtzeSedimentBudget

/-!
# Positive-domain monotonicity of the Yangtze sediment power maps

This module adds only order properties for the printed empirical maps already
defined in `GeoLean.Dynamics.YangtzeSedimentBudget`, for Yang et al. (2015),
DOI `10.1038/srep12581`. The source anchors are physical page 11, Eqs.
(11)–(15), and physical page 12, Eqs. (20)–(21).

Every direct map is proved strictly monotone and monotone on `Set.Ioi 0`.
The proofs use the exact rounded decimal-rational coefficients and exponents
in the imported definitions, including Eq. (15)'s method-equation values
`0.508` and `0.937`. For Eqs. (20)–(21), the second, sediment-inflow argument
is held fixed at a strictly positive value while water discharge varies over
`Set.Ioi 0`; the product base is then strictly positive and strictly increasing.

These are mathematical properties of the declared empirical formulas on their
positive domains. They do not establish calibration-range coverage, observed
monotonic responses, regression confidence, causal attribution, stationarity,
supplementary-data replay, or any full-paper claim.
-/

namespace GeoLean.Dynamics.YangtzeSedimentMonotonicity

open GeoLean.Dynamics.YangtzeSedimentBudget

/-- Eq. (11) is strictly increasing on positive Yichang water discharge. -/
theorem yichang_sediment_strictMonoOn :
    StrictMonoOn yichangSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (11) is nondecreasing on positive Yichang water discharge. -/
theorem yichang_sediment_monotoneOn :
    MonotoneOn yichangSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (12) is strictly increasing on positive Hanjiang water discharge. -/
theorem hanjiang_sediment_strictMonoOn :
    StrictMonoOn hanjiangSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (12) is nondecreasing on positive Hanjiang water discharge. -/
theorem hanjiang_sediment_monotoneOn :
    MonotoneOn hanjiangSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (13) is strictly increasing on positive four-rivers water discharge. -/
theorem four_rivers_sediment_strictMonoOn :
    StrictMonoOn fourRiversSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (13) is nondecreasing on positive four-rivers water discharge. -/
theorem four_rivers_sediment_monotoneOn :
    MonotoneOn fourRiversSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (14) is strictly increasing on positive five-rivers water discharge. -/
theorem five_rivers_sediment_strictMonoOn :
    StrictMonoOn fiveRiversSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (14) is nondecreasing on positive five-rivers water discharge. -/
theorem five_rivers_sediment_monotoneOn :
    MonotoneOn fiveRiversSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (15) is strictly increasing on positive direct Datong water discharge. -/
theorem datong_direct_sediment_strictMonoOn :
    StrictMonoOn datongDirectSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- Eq. (15) is nondecreasing on positive direct Datong water discharge. -/
theorem datong_direct_sediment_monotoneOn :
    MonotoneOn datongDirectSediment (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.le hxy (by norm_num)) (by norm_num)

/-- All five direct water-to-sediment maps are strictly increasing on their
positive water-discharge domains. -/
theorem direct_sediment_maps_strictMonoOn :
    StrictMonoOn yichangSediment (Set.Ioi 0) ∧
      StrictMonoOn hanjiangSediment (Set.Ioi 0) ∧
      StrictMonoOn fourRiversSediment (Set.Ioi 0) ∧
      StrictMonoOn fiveRiversSediment (Set.Ioi 0) ∧
        StrictMonoOn datongDirectSediment (Set.Ioi 0) := by
  exact ⟨yichang_sediment_strictMonoOn, hanjiang_sediment_strictMonoOn,
    four_rivers_sediment_strictMonoOn, five_rivers_sediment_strictMonoOn,
    datong_direct_sediment_strictMonoOn⟩

/-- All five direct water-to-sediment maps are nondecreasing on their positive
water-discharge domains. -/
theorem direct_sediment_maps_monotoneOn :
    MonotoneOn yichangSediment (Set.Ioi 0) ∧
      MonotoneOn hanjiangSediment (Set.Ioi 0) ∧
      MonotoneOn fourRiversSediment (Set.Ioi 0) ∧
      MonotoneOn fiveRiversSediment (Set.Ioi 0) ∧
        MonotoneOn datongDirectSediment (Set.Ioi 0) := by
  exact ⟨yichang_sediment_monotoneOn, hanjiang_sediment_monotoneOn,
    four_rivers_sediment_monotoneOn, five_rivers_sediment_monotoneOn,
    datong_direct_sediment_monotoneOn⟩

/-- With a fixed positive sediment cofactor, Eq. (20) is strictly increasing
in positive Hankou-reach water inflow. -/
theorem hankou_reach_water_strictMonoOn (sediment : ℝ)
    (sedimentPositive : 0 < sediment) :
    StrictMonoOn (fun water => hankouReachSediment water sediment) (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (mul_nonneg hx.le sedimentPositive.le)
      (mul_lt_mul_of_pos_right hxy sedimentPositive) (by norm_num))
    (by norm_num)

/-- With a fixed positive sediment cofactor, Eq. (20) is nondecreasing in
positive Hankou-reach water inflow. -/
theorem hankou_reach_water_monotoneOn (sediment : ℝ)
    (sedimentPositive : 0 < sediment) :
    MonotoneOn (fun water => hankouReachSediment water sediment) (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg hx.le sedimentPositive.le)
      (mul_le_mul_of_nonneg_right hxy sedimentPositive.le) (by norm_num))
    (by norm_num)

/-- With a fixed positive sediment cofactor, Eq. (21) is strictly increasing
in positive Hankou-to-Datong reach water inflow. -/
theorem datong_reach_water_strictMonoOn (sediment : ℝ)
    (sedimentPositive : 0 < sediment) :
    StrictMonoOn (fun water => datongReachSediment water sediment) (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (mul_nonneg hx.le sedimentPositive.le)
      (mul_lt_mul_of_pos_right hxy sedimentPositive) (by norm_num))
    (by norm_num)

/-- With a fixed positive sediment cofactor, Eq. (21) is nondecreasing in
positive Hankou-to-Datong reach water inflow. -/
theorem datong_reach_water_monotoneOn (sediment : ℝ)
    (sedimentPositive : 0 < sediment) :
    MonotoneOn (fun water => datongReachSediment water sediment) (Set.Ioi 0) := by
  intro x hx y _hy hxy
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg hx.le sedimentPositive.le)
      (mul_le_mul_of_nonneg_right hxy sedimentPositive.le) (by norm_num))
    (by norm_num)

#print axioms yichang_sediment_strictMonoOn
#print axioms yichang_sediment_monotoneOn
#print axioms hanjiang_sediment_strictMonoOn
#print axioms hanjiang_sediment_monotoneOn
#print axioms four_rivers_sediment_strictMonoOn
#print axioms four_rivers_sediment_monotoneOn
#print axioms five_rivers_sediment_strictMonoOn
#print axioms five_rivers_sediment_monotoneOn
#print axioms datong_direct_sediment_strictMonoOn
#print axioms datong_direct_sediment_monotoneOn
#print axioms direct_sediment_maps_strictMonoOn
#print axioms direct_sediment_maps_monotoneOn
#print axioms hankou_reach_water_strictMonoOn
#print axioms hankou_reach_water_monotoneOn
#print axioms datong_reach_water_strictMonoOn
#print axioms datong_reach_water_monotoneOn

end GeoLean.Dynamics.YangtzeSedimentMonotonicity
