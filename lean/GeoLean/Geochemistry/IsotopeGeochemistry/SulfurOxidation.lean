import GeoLean.Geochemistry.IsotopeGeochemistry.ExchangeEquilibrium

/-!
Steady sulfur isotope balances for coupled gas, aerosol, and precipitation in Tanaka et al.
(1994). Fluxes use the light-isotope basis.
-/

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

#print axioms product_ratio
#print axioms aerosol_rate_ratio
#print axioms same_endmember_unidentified
#print axioms in_cloud_percent

end GeoLean.Geochemistry.SulfurOxidationMixing

namespace GeoLean.Geochemistry.SulfurOxidationInversion

open GeoLean.Geochemistry.StableIsotopeFractionation (delta fractionation_from_delta)
open GeoLean.Geochemistry.SulfurOxidationMixing (mixedAlpha aerosol_rate_ratio in_cloud_percent)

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

#print axioms aerosol_amplification_from_balances
#print axioms aerosol_odds_from_balances

#print axioms in_cloud_share_from_balances
#print axioms in_cloud_rate_and_measurement_agree

end GeoLean.Geochemistry.SulfurOxidationInversion
