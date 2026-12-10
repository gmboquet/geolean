import Mathlib.Tactic

/-! # Aqueous activities, mineral saturation, and nutrient budgets -/

namespace GeoLean.Geochemistry.XiaoTransportChecks

/-- The mass-action form of Xiao et al. (2011), Eq. 2, with unit pure
phase and water activities. Halving hydrogen activity quarters fugacity
at the same calcium activity and equilibrium constant. -/
theorem carbonate_buffer_fugacity_order {calcium equilibrium hydrogen initial after : ℝ}
    (calciumPositive : 0 < calcium) (equilibriumPositive : 0 < equilibrium)
    (first : calcium * equilibrium * initial = hydrogen^2)
    (second : calcium * equilibrium * after = (hydrogen / 2)^2) :
    4 * after = initial := by
  apply mul_left_cancel₀ (mul_pos calciumPositive equilibriumPositive).ne'
  linear_combination 4 * second - first

/-- First-power affinity member of Chapter 1's mineral-kinetic law.
Positive means dissolution on this choice of rate sign. -/
theorem undersaturation_drives_dissolution {coefficient saturation : ℝ}
    (coefficientPositive : 0 < coefficient) :
    0 < coefficient * (1 - saturation) ↔ saturation < 1 := by
  rw [mul_pos_iff_of_pos_left coefficientPositive, sub_pos]

section IonicStrength

variable {Ion : Type*} [Fintype Ion]

noncomputable def ionicStrength (molality charge : Ion → ℝ) : ℝ :=
  (∑ i, molality i * charge i ^ 2) / 2

/-- Chapter 5's molality-based ionic-strength formula is nonnegative
and homogeneous under common dilution or concentration. -/
theorem ionic_strength_scaling (molality charge : Ion → ℝ) (factor : ℝ)
    (nonnegative : ∀ i, 0 ≤ molality i) :
    0 ≤ ionicStrength molality charge ∧
      ionicStrength (fun i => factor * molality i) charge = factor * ionicStrength molality charge := by
  unfold ionicStrength
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (nonnegative i) (sq_nonneg _)) (by norm_num)
  · rw [← mul_div_assoc, Finset.mul_sum]
    simp only [mul_assoc]

end IonicStrength

/-- Nitrogen-flux budget for the three tracked reservoirs in a wetland
cell. Nitrification and denitrification use the same elemental basis. -/
theorem wetland_nitrogen_budget (ammonia nitrate emitted inlet outlet nitrified denitrified : ℝ) :
    (ammonia + inlet - nitrified) + (nitrate + nitrified - denitrified - outlet) +
        (emitted + denitrified) =
      ammonia + nitrate + emitted + inlet - outlet := by ring

/-- The single-substrate Monod member of the chapter's uptake models
has a strict maximum and reaches half that rate at the half-saturation. -/
theorem monod_uptake_bounds {maximum half substrate : ℝ}
    (positiveMaximum : 0 < maximum) (positiveHalf : 0 < half) (nonnegative : 0 ≤ substrate) :
    0 ≤ maximum * substrate / (half + substrate) ∧
      maximum * substrate / (half + substrate) < maximum ∧
      maximum * half / (half + half) = maximum / 2 := by
  have total := add_pos_of_pos_of_nonneg positiveHalf nonnegative
  refine ⟨div_nonneg (mul_nonneg positiveMaximum.le nonnegative) total.le,
    (div_lt_iff₀ total).mpr ?_, ?_⟩
  · nlinarith [mul_pos positiveMaximum positiveHalf]
  · have halfTotal := add_pos positiveHalf positiveHalf
    apply (div_eq_div_iff halfTotal.ne' (by norm_num)).mpr
    ring

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.XiaoTransportChapters

/-- Chapter 5 §5.3.7, Eq. (5.6), pp. 248–249. Bulk inventory, not
concentration, is the conserved extensive quantity. Net boundary flux is
positive into the control volume. An unchanged concentration yields the
printed rate equality at fixed water inventory. -/
theorem sulfate_stationary_rate (water concentration duration netMineral netIn reduced : ℚ)
    (dt : 0 < duration)
    (balance : water * concentration = water * concentration +
      duration * (netMineral + netIn - reduced)) :
    reduced = netMineral + netIn := by
  have h : duration * (netMineral + netIn - reduced) = 0 := by linarith
  have hz := (mul_eq_zero.mp h).resolve_left (ne_of_gt dt)
  linarith

/-- Table 9.18, p. 473, lists medians, in mg N/L, for two specified sand
gradings. Signed errors here are simulation minus measured effluent. -/
theorem wetland_effluent_median_errors :
    ((0.01 - 0.15 : ℚ) = -0.14 ∧ (41.1 - 38.5 : ℚ) = 2.6) ∧
    ((0.16 - 1.20 : ℚ) = -1.04 ∧ (63.0 - 50.0 : ℚ) = 13) := by norm_num

#print axioms sulfate_stationary_rate
#print axioms wetland_effluent_median_errors

end GeoLean.Geochemistry.XiaoTransportChapters
