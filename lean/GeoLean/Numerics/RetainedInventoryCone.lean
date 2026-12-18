import GeoLean.Numerics.ConservativeMomentumCone
import GeoLean.Numerics.InventoryReconstruction

/-! Additive momentum enclosures with retained water and no depth floor at
vacuum. A finite velocity cap is a conserved-coordinate cone. A quotient
is only introduced on the positive-depth branch. -/
namespace GeoLean.Numerics.RetainedInventoryCone

open ConservativeMomentumCone (abs_charged_momentum_sum_le momentum_eq_zero_of_dry)
open InventoryReconstruction (concentration)
open scoped BigOperators

theorem weighted_donor_cone {ι : Type*} (donors : Finset ι)
    (water momentum : ι → ℝ) (cap : ℝ)
    (nonnegative : ∀ i ∈ donors, 0 ≤ water i)
    (component : ∀ i ∈ donors, |momentum i| ≤ cap * water i) :
    0 ≤ (∑ i ∈ donors, water i) ∧
      |∑ i ∈ donors, momentum i| ≤ cap * (∑ i ∈ donors, water i) := by
  refine ⟨Finset.sum_nonneg nonnegative, ?_⟩
  have charged : ∀ i ∈ donors, |momentum i| ≤ water i * cap :=
    fun i hi => by simpa only [mul_comm] using component i hi
  simpa only [mul_comm] using abs_charged_momentum_sum_le donors water momentum cap charged

/-- A signed impulse charged to a retained water floor needs no division,
including at a dry endpoint. -/
theorem add_source_with_retained_floor {floor retained momentum impulse cap gain : ℝ}
    (floorBelow : floor ≤ retained) (gainNonnegative : 0 ≤ gain)
    (transport : |momentum| ≤ cap * retained) (source : |impulse| ≤ gain * floor) :
    |momentum + impulse| ≤ (cap + gain) * retained := by
  calc
    _ ≤ |momentum| + |impulse| := abs_add_le _ _
    _ ≤ cap * retained + gain * retained :=
      add_le_add transport (source.trans (mul_le_mul_of_nonneg_left floorBelow gainNonnegative))
    _ = _ := by ring

/-- A stand-alone absolute impulse bound can instead be charged using a
guaranteed strictly positive retained depth. -/
theorem add_source_with_positive_floor {floor retained momentum impulse cap sourceCap : ℝ}
    (floorPositive : 0 < floor) (floorBelow : floor ≤ retained)
    (transport : |momentum| ≤ cap * retained) (source : |impulse| ≤ sourceCap) :
    |momentum + impulse| ≤ (cap + sourceCap / floor) * retained := by
  have gainNonnegative : 0 ≤ sourceCap / floor :=
    div_nonneg ((abs_nonneg _).trans source) floorPositive.le
  apply add_source_with_retained_floor floorBelow gainNonnegative transport
  have conversion : sourceCap / floor * floor = sourceCap := by
    exact div_mul_cancel₀ _ floorPositive.ne'
  simpa only [conversion] using source

theorem wet_concentration_iff {depth momentum cap : ℝ} (wet : 0 < depth) :
    |concentration depth momentum| ≤ cap ↔ |momentum| ≤ cap * depth := by
  rw [concentration, if_pos wet, abs_div, abs_of_pos wet, div_le_iff₀ wet]

theorem cone_concentration_and_dry {depth momentum cap : ℝ} (capNonnegative : 0 ≤ cap)
    (cone : |momentum| ≤ cap * depth) :
    |concentration depth momentum| ≤ cap ∧
      (depth = 0 → momentum = 0 ∧ concentration depth momentum = 0) := by
  constructor
  · by_cases wet : 0 < depth
    · exact (wet_concentration_iff wet).2 cone
    · simpa only [concentration, if_neg wet, abs_zero] using capNonnegative
  · intro dry
    exact ⟨momentum_eq_zero_of_dry (by simpa only [mul_comm] using cone) dry,
      by simp [concentration, dry]⟩

/-- A source charged per unit opening inventory can use a positive
floor on total closing inventory, including when nothing is retained.
The retained and arriving loads are signed independently. -/
theorem mixture_cap_with_closing_floor
    {opening openingUpper retained arriving closing floor
      retainedLoad arrivingLoad impulse retainedCap arrivingCap localGain independentCap : ℝ}
    (retainedNonnegative : 0 ≤ retained) (arrivingNonnegative : 0 ≤ arriving)
    (closingBalance : closing = retained + arriving)
    (openingBound : opening ≤ openingUpper) (gainNonnegative : 0 ≤ localGain)
    (floorPositive : 0 < floor) (floorBelow : floor ≤ closing)
    (retainedBound : |retainedLoad| ≤ retainedCap * retained)
    (arrivingBound : |arrivingLoad| ≤ arrivingCap * arriving)
    (sourceBound : |impulse| ≤ localGain * opening + independentCap) :
    |concentration closing (retainedLoad + arrivingLoad + impulse)| ≤
      max retainedCap arrivingCap + (localGain * openingUpper + independentCap) / floor := by
  have transported : |retainedLoad + arrivingLoad| ≤ max retainedCap arrivingCap * closing := by
    calc
      _ ≤ |retainedLoad| + |arrivingLoad| := abs_add_le _ _
      _ ≤ max retainedCap arrivingCap * retained + max retainedCap arrivingCap * arriving :=
        add_le_add
          (retainedBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) retainedNonnegative))
          (arrivingBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) arrivingNonnegative))
      _ = _ := by rw [closingBalance, mul_add]
  have source : |impulse| ≤ localGain * openingUpper + independentCap :=
    sourceBound.trans (add_le_add_right (mul_le_mul_of_nonneg_left openingBound gainNonnegative) _)
  exact (wet_concentration_iff (floorPositive.trans_le floorBelow)).2
    (add_source_with_positive_floor floorPositive floorBelow transported source)

/-- A positive depth in the box realizes the stated velocity exactly when
the conserved momentum is its product with that depth. -/
theorem wet_quotient_eq {depth momentum velocity : ℝ} (wet : 0 < depth) :
    momentum / depth = velocity ↔ momentum = depth * velocity := by
  rw [div_eq_iff wet.ne', mul_comm velocity depth]

/-- Existence of a wet conserved state realizing the velocity in a box.
The lower depth may be zero. Exact vacuum is handled by the dry convention. -/
def WetRatio (depthLo depthHi momentumLo momentumHi cap velocity : ℝ) : Prop :=
  |velocity| ≤ cap ∧ ∃ depth : ℝ,
    depthLo ≤ depth ∧ depth ≤ depthHi ∧ 0 < depth ∧
      momentumLo ≤ depth * velocity ∧ depth * velocity ≤ momentumHi

theorem wet_ratio_positive_iff {depthLo depthHi momentumLo momentumHi cap velocity : ℝ}
    (depthHiPositive : 0 < depthHi) (depthOrder : depthLo ≤ depthHi)
    (momentumOrder : momentumLo ≤ momentumHi) (velocityPositive : 0 < velocity) :
    WetRatio depthLo depthHi momentumLo momentumHi cap velocity ↔
      velocity ≤ cap ∧ momentumLo ≤ depthHi * velocity ∧ depthLo * velocity ≤ momentumHi ∧ 0 < momentumHi := by
  unfold WetRatio
  constructor
  · rintro ⟨velocityCap, depth, low, high, wet, amountLow, amountHigh⟩
    exact ⟨by simpa only [abs_of_pos velocityPositive] using velocityCap,
      amountLow.trans (mul_le_mul_of_nonneg_right high velocityPositive.le),
      (mul_le_mul_of_nonneg_right low velocityPositive.le).trans amountHigh,
      (mul_pos wet velocityPositive).trans_le amountHigh⟩
  · rintro ⟨velocityCap, amountLow, floorHigh, amountHiPositive⟩
    let depth := min depthHi (momentumHi / velocity)
    have wet : 0 < depth := lt_min depthHiPositive (div_pos amountHiPositive velocityPositive)
    have low : depthLo ≤ depth := le_min depthOrder ((le_div_iff₀ velocityPositive).2 floorHigh)
    have high : depth ≤ depthHi := min_le_left _ _
    have amountFloor : momentumLo / velocity ≤ depth :=
      le_min ((div_le_iff₀ velocityPositive).2 amountLow)
        (div_le_div_of_nonneg_right momentumOrder velocityPositive.le)
    exact ⟨by simpa only [abs_of_pos velocityPositive] using velocityCap, depth, low, high, wet,
      (div_le_iff₀ velocityPositive).1 amountFloor, (le_div_iff₀ velocityPositive).1 (min_le_right _ _)⟩

private theorem wet_ratio_reflect (depthLo depthHi momentumLo momentumHi cap velocity : ℝ) :
    WetRatio depthLo depthHi (-momentumHi) (-momentumLo) cap (-velocity) ↔
      WetRatio depthLo depthHi momentumLo momentumHi cap velocity := by
  unfold WetRatio
  constructor
  · rintro ⟨velocityCap, depth, low, high, wet, amountLow, amountHigh⟩
    rw [mul_neg] at amountLow amountHigh
    exact ⟨by simpa only [abs_neg] using velocityCap, depth, low, high, wet,
      by linarith only [amountHigh], by linarith only [amountLow]⟩
  · rintro ⟨velocityCap, depth, low, high, wet, amountLow, amountHigh⟩
    refine ⟨by simpa only [abs_neg] using velocityCap, depth, low, high, wet, ?_, ?_⟩
    · rw [mul_neg]
      exact neg_le_neg amountHigh
    · rw [mul_neg]
      exact neg_le_neg amountLow

theorem wet_ratio_negative_iff {depthLo depthHi momentumLo momentumHi cap velocity : ℝ}
    (depthHiPositive : 0 < depthHi) (depthOrder : depthLo ≤ depthHi)
    (momentumOrder : momentumLo ≤ momentumHi) (velocityNegative : velocity < 0) :
    WetRatio depthLo depthHi momentumLo momentumHi cap velocity ↔
      -cap ≤ velocity ∧ depthHi * velocity ≤ momentumHi ∧ momentumLo ≤ depthLo * velocity ∧ momentumLo < 0 := by
  have positive := wet_ratio_positive_iff (depthLo := depthLo) (depthHi := depthHi)
    (momentumLo := -momentumHi) (momentumHi := -momentumLo) (cap := cap) (velocity := -velocity)
    depthHiPositive depthOrder (neg_le_neg momentumOrder) (neg_pos.mpr velocityNegative)
  rw [wet_ratio_reflect depthLo depthHi momentumLo momentumHi cap velocity] at positive
  constructor
  · intro feasible
    obtain ⟨bound, up, lo, negative⟩ := positive.mp feasible
    rw [mul_neg] at up lo
    exact ⟨by linarith only [bound], by linarith only [up], by linarith only [lo], neg_pos.mp negative⟩
  · rintro ⟨bound, up, lo, negative⟩
    refine positive.mpr ⟨by linarith only [bound], ?_, ?_, neg_pos.mpr negative⟩
    · rw [mul_neg]
      exact neg_le_neg up
    · rw [mul_neg]
      exact neg_le_neg lo

theorem wet_ratio_zero_iff {depthLo depthHi momentumLo momentumHi cap : ℝ}
    (depthHiPositive : 0 < depthHi) (depthOrder : depthLo ≤ depthHi) :
    WetRatio depthLo depthHi momentumLo momentumHi cap 0 ↔
      0 ≤ cap ∧ momentumLo ≤ 0 ∧ 0 ≤ momentumHi := by
  unfold WetRatio
  constructor
  · rintro ⟨velocityCap, depth, _, _, _, low, high⟩
    simpa only [abs_zero, mul_zero] using
      (show |(0 : ℝ)| ≤ cap ∧ momentumLo ≤ depth * 0 ∧ depth * 0 ≤ momentumHi from
        ⟨velocityCap, low, high⟩)
  · rintro ⟨capNonnegative, low, high⟩
    exact ⟨by simpa only [abs_zero] using capNonnegative, depthHi, depthOrder, le_rfl, depthHiPositive,
      by simpa only [mul_zero] using low, by simpa only [mul_zero] using high⟩

/-- Depth-squared hydrostatic loading can be charged per opening depth
when the whole depth support lies below a finite maximum. -/
theorem depth_squared_charge {coefficient depth maximum : ℝ}
    (depthNonnegative : 0 ≤ depth) (upper : depth ≤ maximum) :
    |coefficient * depth ^ 2| ≤ (|coefficient| * maximum) * depth := by
  calc
    _ = (|coefficient| * depth) * depth := by
      simp only [abs_mul, pow_two, abs_of_nonneg depthNonnegative, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left upper (abs_nonneg _)) depthNonnegative

end GeoLean.Numerics.RetainedInventoryCone
