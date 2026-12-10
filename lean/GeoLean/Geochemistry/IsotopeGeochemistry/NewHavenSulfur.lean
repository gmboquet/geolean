import GeoLean.Geochemistry.IsotopeGeochemistry.SulfurOxidation

/-!
New Haven SO₂ field and laboratory comparisons. The printed endmembers, gas and aerosol
measurements instantiate the steady-state sulfur isotope balances.
-/

namespace GeoLean.Geochemistry.SulfurOxidationMixing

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

#print axioms printed_aerosol_delta_differences
#print axioms printed_table_count_sum_and_maximum
#print axioms lab_fit_oh_25C
#print axioms lab_fit_aqueous_25C
#print axioms calibrated_mixture_excludes_reported_aerosol_delta

end GeoLean.Geochemistry.SulfurOxidationMixing

namespace GeoLean.Geochemistry.SulfurOxidationInversion

open GeoLean.Geochemistry.SulfurOxidationMixing
  (mixedAlpha calibrated_mixture_excludes_reported_aerosol_delta)

/-- The conditions that tie a Table 1 row to the stated two-path model.
The reported delta values and endmembers are literal decimal values. -/
structure NewHavenAerosolCase (reportedGas reportedAerosol : ℝ) where
  gas : SulfurAmounts
  aerosol : SulfurAmounts
  standard : ℝ
  homogeneous : ℝ
  heterogeneous : ℝ
  gasLightPositive : 0 < gas.light
  gasHeavyPositive : 0 < gas.heavy
  standardPositive : 0 < standard
  homogeneousPositive : 0 < homogeneous
  heterogeneousNonnegative : 0 ≤ heterogeneous
  measuredGas : gas.relativeTo standard = reportedGas
  measuredAerosol : aerosol.relativeTo standard = reportedAerosol
  balance : AerosolBalance gas aerosol homogeneous heterogeneous 0.991 1.0165

theorem NewHavenAerosolCase.reported_rate_ratio {reportedGas reportedAerosol : ℝ}
    (period : NewHavenAerosolCase reportedGas reportedAerosol) :
    period.heterogeneous / period.homogeneous =
      aerosolOdds 0.991 1.0165 reportedGas reportedAerosol := by
  have inverse := aerosol_odds_from_balances period.gasLightPositive
    period.gasHeavyPositive period.standardPositive period.homogeneousPositive
    period.heterogeneousNonnegative (by norm_num : (0.991 : ℝ) ≠ 1.0165) period.balance
  simpa only [period.measuredGas, period.measuredAerosol] using inverse

/-- One proof from the steady-state isotope inventories, the published
endmembers and each pair of Table 1 measurements to the two exact
heterogeneous/homogeneous ratios. -/
theorem new_haven_table1_from_balances
    (august : NewHavenAerosolCase 3.4 4.0) (october : NewHavenAerosolCase 3.0 3.1) :
    august.heterogeneous / august.homogeneous = 32102 / 53187 ∧
    october.heterogeneous / october.homogeneous = 18254 / 32899 := by
  constructor
  · rw [august.reported_rate_ratio]
    norm_num [aerosolOdds, relativeAlpha]
  · rw [october.reported_rate_ratio]
    norm_num [aerosolOdds, relativeAlpha]

/-- Both printed pairs are attainable by nonnegative rates with the
nominal endmembers, after normalizing the homogeneous rate to one. -/
theorem new_haven_table1_normalized_splits :
    mixedAlpha 1 (32102 / 53187) 0 0.991 1.0165 0 = relativeAlpha 3.4 4.0 ∧
    mixedAlpha 1 (18254 / 32899) 0 0.991 1.0165 0 = relativeAlpha 3.0 3.1 := by
  norm_num [mixedAlpha, relativeAlpha]

/-- Holding the computed homogeneous endmember fixed, varying only the
aqueous endmember over its quoted range preserves the paper's 0.48–0.65
conclusion for both printed Table 1 inputs. -/
theorem new_haven_table1_aqueous_sensitivity
    {gas aerosol : SulfurAmounts} {hom het alphaHet standard : ℝ}
    (gasLightPositive : 0 < gas.light) (gasHeavyPositive : 0 < gas.heavy)
    (standardPositive : 0 < standard) (homPositive : 0 < hom) (hetNonnegative : 0 ≤ het)
    (aqueousLower : 1.0155 ≤ alphaHet) (aqueousUpper : alphaHet ≤ 1.0175)
    (tableOne : (gas.relativeTo standard = 3.4 ∧ aerosol.relativeTo standard = 4.0) ∨
      (gas.relativeTo standard = 3.0 ∧ aerosol.relativeTo standard = 3.1))
    (balance : AerosolBalance gas aerosol hom het 0.991 alphaHet) :
    0.48 ≤ het / hom ∧ het / hom ≤ 0.65 := by
  rw [aerosol_odds_from_balances gasLightPositive gasHeavyPositive standardPositive
    homPositive hetNonnegative (by linarith : (0.991 : ℝ) ≠ alphaHet) balance]
  rcases tableOne with ⟨gasDelta, aerosolDelta⟩ | ⟨gasDelta, aerosolDelta⟩
  · rw [gasDelta, aerosolDelta]
    have observed : relativeAlpha 3.4 4.0 = 5020 / 5017 := by
      norm_num [relativeAlpha]
    have gap : 0 < alphaHet - 5020 / 5017 := by linarith
    unfold aerosolOdds
    rw [observed]
    exact ⟨(le_div_iff₀ gap).2 (by linarith), (div_le_iff₀ gap).2 (by linarith)⟩
  · rw [gasDelta, aerosolDelta]
    have observed : relativeAlpha 3.0 3.1 = 10031 / 10030 := by
      norm_num [relativeAlpha]
    have gap : 0 < alphaHet - 10031 / 10030 := by linarith
    unfold aerosolOdds
    rw [observed]
    exact ⟨(le_div_iff₀ gap).2 (by linarith), (div_le_iff₀ gap).2 (by linarith)⟩

/-- From the original balance equations through the actual observed delta
difference, neither Table 1 pair can be matched by the restricted
25 °C mixture with the Harris et al. laboratory lower bounds. -/
theorem laboratory_endmembers_exclude_table1_difference
    {gas aerosol : SulfurAmounts} {hom het alphaHom alphaHet standard : ℝ}
    (gasLightPositive : 0 < gas.light) (gasHeavyPositive : 0 < gas.heavy)
    (standardPositive : 0 < standard)
    (homNonnegative : 0 ≤ hom) (hetNonnegative : 0 ≤ het) (totalPositive : 0 < hom + het)
    (homLower : 1.00595 ≤ alphaHom) (hetLower : 1.01175 ≤ alphaHet)
    (gasLower : 3 ≤ gas.relativeTo standard)
    (difference : aerosol.relativeTo standard - gas.relativeTo standard ≤ 0.6)
    (balance : AerosolBalance gas aerosol hom het alphaHom alphaHet) : False := by
  have mixture := aerosol_amplification_from_balances gasLightPositive gasHeavyPositive
    standardPositive totalPositive balance
  have interval := calibrated_mixture_excludes_reported_aerosol_delta homNonnegative
    hetNonnegative totalPositive gasLower homLower hetLower
  rw [← mixture] at interval
  have basis : (1000 : ℝ) + gas.relativeTo standard ≠ 0 := by
    apply ne_of_gt
    linarith
  have deltaDifference :
      (1000 + gas.relativeTo standard) *
        (relativeAlpha (gas.relativeTo standard) (aerosol.relativeTo standard) - 1) =
      aerosol.relativeTo standard - gas.relativeTo standard := by
    unfold relativeAlpha
    field_simp [basis]
    ring
  rw [deltaDifference] at interval
  linarith

#print axioms NewHavenAerosolCase.reported_rate_ratio
#print axioms new_haven_table1_from_balances
#print axioms new_haven_table1_normalized_splits
#print axioms new_haven_table1_aqueous_sensitivity

#print axioms laboratory_endmembers_exclude_table1_difference

end GeoLean.Geochemistry.SulfurOxidationInversion
