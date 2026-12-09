import Mathlib.Tactic

/-! Isotope inventory and comparison cases for the New Haven SO₂ study.
Fluxes are on a light-isotope basis. A source-independent comparison still
requires comparable chemistry, temperature, and measurement support. -/

namespace GeoLean.Geochemistry.SulfurOxidationMixing

/-- Effective heavy/light fractionation for homogeneous, heterogeneous and
    in-cloud production, with species in the selected steady-state balance. -/
noncomputable def mixedAlpha (hom het cloud alphaHom alphaHet alphaCloud : ℝ) : ℝ :=
  (hom * alphaHom + het * alphaHet + cloud * alphaCloud) / (hom + het + cloud)

/-- Multiply each light-isotope flux by the source isotope ratio and its
    pathway fractionation to obtain the heavy flux. Adding the two isotope
    inventories gives the product isotope ratio. -/
theorem product_ratio (hom het cloud alphaHom alphaHet alphaCloud sourceRatio : ℝ) :
    (hom * (sourceRatio * alphaHom) + het * (sourceRatio * alphaHet) +
      cloud * (sourceRatio * alphaCloud)) / (hom + het + cloud) =
      sourceRatio * mixedAlpha hom het cloud alphaHom alphaHet alphaCloud := by
  unfold mixedAlpha
  rw [← mul_div_assoc]
  congr 1
  ring

/-- Equation (13) inverts the two-path aerosol balance when there is no
    cloud contribution and the measured mixture differs from the wet path. -/
theorem aerosol_rate_ratio {hom het alphaHom alphaHet : ℝ}
    (homPositive : 0 < hom) (hetNonnegative : 0 ≤ het)
    (distinct : alphaHom ≠ alphaHet) :
    let observed := mixedAlpha hom het 0 alphaHom alphaHet 0
    het / hom = (observed - alphaHom) / (alphaHet - observed) := by
  dsimp only [mixedAlpha]
  simp only [zero_mul, add_zero]
  have total : hom + het ≠ 0 := (add_pos_of_pos_of_nonneg homPositive hetNonnegative).ne'
  have separation :
      alphaHet - (hom * alphaHom + het * alphaHet) / (hom + het) ≠ 0 := by
    intro equal
    have h : alphaHet = (hom * alphaHom + het * alphaHet) / (hom + het) :=
      sub_eq_zero.mp equal
    have cross := (eq_div_iff total).mp h
    apply distinct
    exact mul_left_cancel₀ homPositive.ne' (by linarith [cross])
  apply (div_eq_div_iff homPositive.ne' separation).mpr
  field_simp
  ring

/-- If both endmembers fractionate identically, the aerosol ratio is
    constant over every nonnegative split of a positive total rate. -/
theorem same_endmember_unidentified {hom het alpha : ℝ} (positive : 0 < hom + het) :
    mixedAlpha hom het 0 alpha alpha 0 = alpha := by
  simp only [mixedAlpha, zero_mul, add_zero, ← add_mul]
  exact (div_eq_iff positive.ne').mpr (mul_comm _ _)

/-- Equation (16), after substituting the observed ratio of oxidation
    channels. Here A = het/hom and B = cloud/het. -/
theorem in_cloud_percent {hom het cloud : ℝ}
    (homPositive : 0 < hom) (hetPositive : 0 < het) (cloudNonnegative : 0 ≤ cloud) :
    let a := het / hom
    let b := cloud / het
    100 * cloud / (hom + het + cloud) = 100 * (a * b) / (1 + a + a * b) := by
  dsimp only
  have total := (add_pos_of_pos_of_nonneg (add_pos homPositive hetPositive) cloudNonnegative).ne'
  have denominator : 1 + het / hom + het / hom * (cloud / het) ≠ 0 := by
    apply ne_of_gt
    positivity
  apply (div_eq_div_iff total denominator).mpr
  field_simp

/-- Table 1, aerosol minus gas for the two displayed sampling periods. -/
theorem printed_aerosol_delta_differences :
    (4.0 - 3.4 : ℚ) = 0.6 ∧ (3.1 - 3.0 : ℚ) = 0.1 := by
  norm_num

/-- Tanaka et al. (1994), Table 2, with parenthesized zeros read as printed. -/
def printedInCloudPercentages : List ℕ := [5, 3, 14, 14, 28, 14, 0, 6, 33, 0, 27]

theorem printed_table_count_sum_and_maximum :
    printedInCloudPercentages.length = 11 ∧ printedInCloudPercentages.sum = 144 ∧
      printedInCloudPercentages.max? = some 33 := by
  decide

/-- A coordinatewise coefficient interval from Harris et al. (2012) is used
    directly, without a claim about the joint coverage of fitted coefficients. -/
theorem lab_fit_oh_25C {intercept slope : ℝ}
    (interceptLower : 1.0082 ≤ intercept) (interceptUpper : intercept ≤ 1.0096)
    (slopeLower : -0.00001 ≤ slope) (slopeUpper : slope ≤ 0.00009) :
    (0.991 : ℝ) < 1.00595 ∧
      1.00595 ≤ intercept - 25 * slope ∧ intercept - 25 * slope ≤ 1.00985 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> linarith

theorem lab_fit_aqueous_25C {intercept slope : ℝ}
    (interceptLower : 1.0148 ≤ intercept) (slopeUpper : slope ≤ 0.000122) :
    (1.01175 : ℝ) ≤ intercept - 25 * slope := by
  linarith

/-- Combining the experimental intervals with the paper's two-path
    steady-state equation rules out the small reported aerosol difference
    at the comparison temperature and selected SO₂ isotope composition. -/
theorem calibrated_mixture_excludes_reported_aerosol_delta
    {hom het alphaHom alphaHet gasDelta : ℝ}
    (homNonnegative : 0 ≤ hom) (hetNonnegative : 0 ≤ het)
    (positiveTotal : 0 < hom + het)
    (gasLower : 3 ≤ gasDelta)
    (homLower : 1.00595 ≤ alphaHom) (hetLower : 1.01175 ≤ alphaHet) :
    5.9 < (1000 + gasDelta) * (mixedAlpha hom het 0 alphaHom alphaHet 0 - 1) := by
  have bound : (1.00595 : ℝ) ≤ mixedAlpha hom het 0 alphaHom alphaHet 0 := by
    simp only [mixedAlpha, zero_mul, add_zero]
    apply (le_div_iff₀ positiveTotal).mpr
    nlinarith [mul_nonneg homNonnegative (sub_nonneg.mpr homLower),
      mul_nonneg hetNonnegative (sub_nonneg.mpr hetLower)]
  calc
    (5.9 : ℝ) < 1003 * (1.00595 - 1) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (sub_le_sub_right bound 1) (by norm_num) (by linarith)

#print axioms product_ratio
#print axioms aerosol_rate_ratio
#print axioms same_endmember_unidentified
#print axioms in_cloud_percent
#print axioms printed_aerosol_delta_differences
#print axioms printed_table_count_sum_and_maximum
#print axioms lab_fit_oh_25C
#print axioms lab_fit_aqueous_25C
#print axioms calibrated_mixture_excludes_reported_aerosol_delta

end GeoLean.Geochemistry.SulfurOxidationMixing
