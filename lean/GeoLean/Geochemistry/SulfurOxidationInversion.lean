import GeoLean.Geochemistry.StableIsotopeFractionation
import GeoLean.Geochemistry.SulfurOxidationMixing

/-! End-to-end isotopic inference for the steady-state balances of Tanaka,
Rye, Xiao and Lasaga (1994). The balance and constant-endmember assumptions
describe the physical model. The numerical cases use the paper's printed
data and identify the rates on the model's light-isotope basis. -/

namespace GeoLean.Geochemistry.SulfurOxidationInversion

open GeoLean.Geochemistry.StableIsotopeFractionation (delta fractionation_from_delta)
open GeoLean.Geochemistry.SulfurOxidationMixing
  (mixedAlpha aerosol_rate_ratio in_cloud_percent
    calibrated_mixture_excludes_reported_aerosol_delta)

structure SulfurAmounts where
  light : ℝ
  heavy : ℝ

noncomputable def SulfurAmounts.ratio (sulfur : SulfurAmounts) : ℝ :=
  sulfur.heavy / sulfur.light

noncomputable def SulfurAmounts.relativeTo (sulfur : SulfurAmounts) (standard : ℝ) : ℝ :=
  delta sulfur.ratio standard

/-- Equations (8) and (9). At steady state, the removed aerosol flux
matches total production on each isotope basis. The two light-isotope
rates use the same gaseous SO₂ concentrations and the heavy rates are
their respective multiples by the two fractionation factors. The model
takes aerosol removal to have the same rate constant for both isotopes. -/
structure AerosolBalance
    (gas removed : SulfurAmounts) (hom het alphaHom alphaHet : ℝ) : Prop where
  light : removed.light = (hom + het) * gas.light
  heavy : removed.heavy = (hom * alphaHom + het * alphaHet) * gas.heavy

noncomputable def relativeAlpha (gasDelta productDelta : ℝ) : ℝ :=
  (1000 + productDelta) / (1000 + gasDelta)

/-- The isotope inventories and measured delta definition together give
the aerosol mixture used in Equation (13). -/
theorem aerosol_amplification_from_balances
    {gas aerosol : SulfurAmounts} {hom het alphaHom alphaHet standard : ℝ}
    (gasLightPositive : 0 < gas.light) (gasHeavyPositive : 0 < gas.heavy)
    (standardPositive : 0 < standard) (totalPositive : 0 < hom + het)
    (balance : AerosolBalance gas aerosol hom het alphaHom alphaHet) :
    relativeAlpha (gas.relativeTo standard) (aerosol.relativeTo standard) =
      mixedAlpha hom het 0 alphaHom alphaHet 0 := by
  unfold relativeAlpha SulfurAmounts.relativeTo
  have gasRatioPositive : 0 < gas.ratio := div_pos gasHeavyPositive gasLightPositive
  rw [← fractionation_from_delta gasRatioPositive standardPositive]
  simp only [SulfurAmounts.ratio, balance.light, balance.heavy,
    mixedAlpha, zero_mul, add_zero]
  field_simp [gasLightPositive.ne', gasHeavyPositive.ne', totalPositive.ne']

noncomputable def aerosolOdds (alphaHom alphaHet gasDelta aerosolDelta : ℝ) : ℝ :=
  let observed := relativeAlpha gasDelta aerosolDelta
  (observed - alphaHom) / (alphaHet - observed)

/-- The inferred ratio is identifiable when the two endmembers differ.
No absolute scaling of the pathway rates follows from their isotope ratio. -/
theorem aerosol_odds_from_balances
    {gas aerosol : SulfurAmounts} {hom het alphaHom alphaHet standard : ℝ}
    (gasLightPositive : 0 < gas.light) (gasHeavyPositive : 0 < gas.heavy)
    (standardPositive : 0 < standard) (homPositive : 0 < hom) (hetNonnegative : 0 ≤ het)
    (distinct : alphaHom ≠ alphaHet)
    (balance : AerosolBalance gas aerosol hom het alphaHom alphaHet) :
    het / hom =
      aerosolOdds alphaHom alphaHet (gas.relativeTo standard) (aerosol.relativeTo standard) := by
  have mixture := aerosol_amplification_from_balances gasLightPositive gasHeavyPositive
    standardPositive (add_pos_of_pos_of_nonneg homPositive hetNonnegative) balance
  unfold aerosolOdds
  rw [mixture]
  exact aerosol_rate_ratio homPositive hetNonnegative distinct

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

/-- Equations (10) and (11) add the in-cloud sulfur to the scavenged
aerosol sulfur. Delta is affine in isotope ratio, so the increase in
precipitation delta is the in-cloud light-sulfur share times the
difference between the cloud and aerosol endmembers. -/
theorem in_cloud_share_from_balances
    {gas aerosol rain : SulfurAmounts} {cloudRate alphaCloud standard : ℝ}
    (gasPositive : 0 < gas.light) (aerosolPositive : 0 < aerosol.light)
    (cloudNonnegative : 0 ≤ cloudRate) (standardPositive : 0 < standard)
    (lightBalance : rain.light = aerosol.light + cloudRate * gas.light)
    (heavyBalance : rain.heavy = aerosol.heavy + cloudRate * alphaCloud * gas.heavy)
    (distinct : delta (alphaCloud * gas.ratio) standard ≠ aerosol.relativeTo standard) :
    100 * (cloudRate * gas.light) / rain.light =
      100 * (rain.relativeTo standard - aerosol.relativeTo standard) /
        (delta (alphaCloud * gas.ratio) standard - aerosol.relativeTo standard) := by
  have totalPositive : 0 < aerosol.light + cloudRate * gas.light :=
    add_pos_of_pos_of_nonneg aerosolPositive (mul_nonneg cloudNonnegative gasPositive.le)
  have mixing : rain.ratio - aerosol.ratio =
      cloudRate * gas.light / rain.light * (alphaCloud * gas.ratio - aerosol.ratio) := by
    unfold SulfurAmounts.ratio
    rw [lightBalance, heavyBalance]
    field_simp [gasPositive.ne', aerosolPositive.ne', totalPositive.ne']
    ring
  have deltaMixing : rain.relativeTo standard - aerosol.relativeTo standard =
      cloudRate * gas.light / rain.light *
        (delta (alphaCloud * gas.ratio) standard - aerosol.relativeTo standard) := by
    unfold SulfurAmounts.relativeTo delta
    field_simp [standardPositive.ne']
    linear_combination mixing
  apply (eq_div_iff (sub_ne_zero.mpr distinct)).mpr
  linear_combination -100 * deltaMixing

/-- Equations (8)–(11) give the same in-cloud percentage from the
pathway rates in Equation (16) and from the rain and aerosol isotope
measurements when the in-cloud endmember is supplied. -/
theorem in_cloud_rate_and_measurement_agree
    {gas aerosol rain : SulfurAmounts}
    {hom het cloudRate alphaHom alphaHet alphaCloud standard : ℝ}
    (gasPositive : 0 < gas.light) (homPositive : 0 < hom) (hetPositive : 0 < het)
    (cloudNonnegative : 0 ≤ cloudRate) (standardPositive : 0 < standard)
    (aerosolBalance : AerosolBalance gas aerosol hom het alphaHom alphaHet)
    (lightBalance : rain.light = aerosol.light + cloudRate * gas.light)
    (heavyBalance : rain.heavy = aerosol.heavy + cloudRate * alphaCloud * gas.heavy)
    (distinct : delta (alphaCloud * gas.ratio) standard ≠ aerosol.relativeTo standard) :
    let a := het / hom
    let b := cloudRate / het
    100 * (a * b) / (1 + a + a * b) =
      100 * (rain.relativeTo standard - aerosol.relativeTo standard) /
        (delta (alphaCloud * gas.ratio) standard - aerosol.relativeTo standard) := by
  dsimp only
  have aerosolPositive : 0 < aerosol.light := by
    rw [aerosolBalance.light]
    exact mul_pos (add_pos homPositive hetPositive) gasPositive
  have totalPositive : 0 < hom + het + cloudRate :=
    add_pos_of_pos_of_nonneg (add_pos homPositive hetPositive) cloudNonnegative
  have lightShare :
      100 * cloudRate / (hom + het + cloudRate) =
        100 * (cloudRate * gas.light) / rain.light := by
    rw [lightBalance, aerosolBalance.light, ← add_mul]
    field_simp [gasPositive.ne', totalPositive.ne']
  calc
    _ = 100 * cloudRate / (hom + het + cloudRate) :=
      (in_cloud_percent homPositive hetPositive cloudNonnegative).symm
    _ = 100 * (cloudRate * gas.light) / rain.light := lightShare
    _ = _ := in_cloud_share_from_balances gasPositive aerosolPositive cloudNonnegative
      standardPositive lightBalance heavyBalance distinct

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

#print axioms aerosol_amplification_from_balances
#print axioms aerosol_odds_from_balances
#print axioms NewHavenAerosolCase.reported_rate_ratio
#print axioms new_haven_table1_from_balances
#print axioms new_haven_table1_normalized_splits
#print axioms new_haven_table1_aqueous_sensitivity
#print axioms in_cloud_share_from_balances
#print axioms in_cloud_rate_and_measurement_agree
#print axioms laboratory_endmembers_exclude_table1_difference

end GeoLean.Geochemistry.SulfurOxidationInversion
