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

namespace GeoLean.Geochemistry.SulfurOxidationInversion

open GeoLean.Geochemistry.SulfurOxidationMixing (mixedAlpha)

/-- Harris (2012) Table 4 against the 1994 gas-phase estimate. Allow
half a last place at 25 °C, a change of 0.00001 per degree and twice
the reported chamber standard deviation at each temperature. -/
theorem chamber_oh_gaps {central a19 a38 o19 o38 : ℝ}
    (printed : |central - 0.991| ≤ 0.0005)
    (t19 : |a19 - central| ≤ 6 * 0.00001)
    (t38 : |a38 - central| ≤ 13 * 0.00001)
    (obs19 : |o19 - 1.0113| ≤ 2 * 0.0024)
    (obs38 : |o38 - 1.0052| ≤ 2 * 0.0028) :
    0.01494 ≤ o19 - a19 ∧ 0.00797 ≤ o38 - a38 := by
  constructor <;> linarith [(abs_le.mp printed).2, (abs_le.mp t19).2,
    (abs_le.mp t38).2, (abs_le.mp obs19).1, (abs_le.mp obs38).1]

/-- Table 1, measured gas and aerosol delta values with a ±0.25 per mille
sensitivity and the original heterogeneous endmember with ±0.001. Include
both data errors simultaneously, with the gas value also in the denominator. -/
theorem new_haven_odds_enclosures {gas aerosol wet : ℝ}
    (wetLo : 1.0155 ≤ wet) (wetHi : wet ≤ 1.0175) :
    (|gas - 3.4| ≤ 0.25 → |aerosol - 4| ≤ 0.25 →
      aerosolOdds 0.991 wet gas aerosol ∈ Set.Icc 0.5229 0.701) ∧
    (|gas - 3| ≤ 0.25 → |aerosol - 3.1| ≤ 0.25 →
      aerosolOdds 0.991 wet gas aerosol ∈ Set.Icc 0.4805 0.6442) := by
  constructor
  · intro hg ha
    obtain ⟨g1,g2⟩ := abs_le.mp hg
    obtain ⟨a1,a2⟩ := abs_le.mp ha
    have pos : 0 < 1000 + gas := by linarith
    have low : 100375 / 100365 ≤ relativeAlpha gas aerosol :=
      (le_div_iff₀ pos).mpr (by linarith)
    have high : relativeAlpha gas aerosol ≤ 100425 / 100315 :=
      (div_le_iff₀ pos).mpr (by linarith)
    have gap : 0 < wet - relativeAlpha gas aerosol := by linarith
    exact ⟨(le_div_iff₀ gap).mpr (by linarith), (div_le_iff₀ gap).mpr (by linarith)⟩
  · intro hg ha
    obtain ⟨g1,g2⟩ := abs_le.mp hg
    obtain ⟨a1,a2⟩ := abs_le.mp ha
    have pos : 0 < 1000 + gas := by linarith
    have low : 100285 / 100325 ≤ relativeAlpha gas aerosol :=
      (le_div_iff₀ pos).mpr (by linarith)
    have high : relativeAlpha gas aerosol ≤ 100335 / 100275 :=
      (div_le_iff₀ pos).mpr (by linarith)
    have gap : 0 < wet - relativeAlpha gas aerosol := by linarith
    exact ⟨(le_div_iff₀ gap).mpr (by linarith), (div_le_iff₀ gap).mpr (by linarith)⟩

/-- The August upper corner is attainable by positive light-sulfur rates.
The 0.65 upper estimate is therefore sensitive to the measurement bounds. -/
theorem august_perturbed_witness :
    ∃ ratio : ℝ, 0.7009 < ratio ∧
      mixedAlpha 1 ratio 0 0.991 1.0155 0 = relativeAlpha 3.15 4.25 := by
  exact ⟨aerosolOdds 0.991 1.0155 3.15 4.25, by norm_num [aerosolOdds, relativeAlpha, mixedAlpha]⟩

/-- Two distinct normalized allocations of light sulfur produce the same
measured ratio. The first combines iron and OH, the second iron and
peroxide/ozone. The common Fe endmember is fixed across both allocations. -/
theorem iron_pathway_ambiguity {fe observation oh aqueous : ℝ}
    (light : fe < observation) (heavy : observation < oh) (ordered : oh < aqueous) :
    ∃ f g : ℝ, 0 < f ∧ f < g ∧ g < 1 ∧
      mixedAlpha f (1-f) 0 fe oh 0 = observation ∧
      mixedAlpha g (1-g) 0 fe aqueous 0 = observation := by
  have a := sub_pos.mpr (light.trans heavy)
  have b := sub_pos.mpr ((light.trans heavy).trans ordered)
  have construct (x : ℝ) (p : 0 < x-fe) :
      mixedAlpha ((x-observation)/(x-fe)) (1-(x-observation)/(x-fe)) 0 fe x 0 =
        observation := by
    unfold mixedAlpha
    rw [add_sub_cancel, add_zero, div_one]
    field_simp
    ring
  refine ⟨(oh-observation)/(oh-fe), (aqueous-observation)/(aqueous-fe),
    div_pos (sub_pos.mpr heavy) a, (div_lt_div_iff₀ a b).mpr ?_,
    (div_lt_one b).mpr (by linarith), construct oh a, construct aqueous b⟩
  linarith [mul_pos (sub_pos.mpr light) (sub_pos.mpr ordered)]

/-- Both New Haven measurement boxes. The Fe and OH intervals use the
19 °C Harris chamber values ± one reported standard deviation. The
aqueous factor is the nominal 19 °C regression. Field applicability of
these laboratory endmembers remains an independent premise. -/
theorem new_haven_iron_uncertainty {gas aerosol fe oh : ℝ}
    (row : (|gas - 3.4| ≤ 0.25 ∧ |aerosol - 4| ≤ 0.25) ∨
      (|gas - 3| ≤ 0.25 ∧ |aerosol - 3.1| ≤ 0.25))
    (iron : |fe - 0.9894| ≤ 0.0043) (hydroxyl : |oh - 1.0113| ≤ 0.0024) :
    ∃ f g : ℝ, 0 < f ∧ f < g ∧ g < 1 ∧
      mixedAlpha f (1-f) 0 fe oh 0 = relativeAlpha gas aerosol ∧
      mixedAlpha g (1-g) 0 fe (1.0167 - 0.000087*19) 0 = relativeAlpha gas aerosol := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hydroxyl
  have upper := (abs_le.mp iron).2
  rcases row with ⟨g,a⟩|⟨g,a⟩
  all_goals
    obtain ⟨g1,g2⟩ := abs_le.mp g
    obtain ⟨a1,a2⟩ := abs_le.mp a
    have pos : 0 < 1000 + gas := by linarith
    apply iron_pathway_ambiguity
    · exact lt_of_le_of_lt (by linarith : fe ≤ 0.9937) ((lt_div_iff₀ pos).mpr (by linarith))
    · exact lt_of_lt_of_le ((div_lt_iff₀ pos).mpr (by linarith)) (by linarith : 1.0089 ≤ oh)
    · linarith

#print axioms chamber_oh_gaps
#print axioms new_haven_odds_enclosures
#print axioms august_perturbed_witness
#print axioms iron_pathway_ambiguity
#print axioms new_haven_iron_uncertainty

end GeoLean.Geochemistry.SulfurOxidationInversion

namespace GeoLean.Geochemistry.IsotopeGeochemistry.NewHavenSulfur.SulfurScavenging

open GeoLean.Geochemistry.SulfurOxidationMixing (mixedAlpha)

/-- Normalize all 32S rates by the homogeneous rate.
A and B are Tanaka et al.'s heterogeneous/homogeneous and cloud/heterogeneous ratios. -/
theorem normalized_inventory {g t c h w z : ℝ} (hg : 0 < g) (ht : 0 < t)
    (hc : 0 ≤ c) :
    let a := t/g
    let b := c/t
    mixedAlpha g t c h w z * (1+a+a*b) = h+a*w+a*b*z := by
  dsimp only [mixedAlpha]
  have s : 0 < g+t+c := by positivity
  field_simp

/-- Eq. 12 inverted with distinct cloud and heterogeneous endmembers. -/
theorem generalized_cloud_odds {a b h w z q : ℝ} (ha : 0 < a) (sep : q ≠ z)
    (mix : q * (1+a+a*b) = h+a*w+a*b*z) :
    b = (h + a*w - q*(1+a)) / ((q-z)*a) := by
  apply (eq_div_iff (mul_ne_zero (sub_ne_zero.mpr sep) ha.ne')).mpr
  linarith

/-- The printed Eq. 17 requires equal cloud and heterogeneous endmembers
when both pathways are present and alpha1=h, alpha2=w. -/
theorem printed_cloud_odds_iff {a b h w z q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (sep : q ≠ w)
    (mix : q * (1+a+a*b) = h+a*w+a*b*z) :
    b = (h-q)/((q-w)*a) - 1 ↔ z = w := by
  rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero (sub_ne_zero.mpr sep) ha.ne')]
  constructor
  · intro p
    apply mul_left_cancel₀ (mul_pos ha hb).ne'
    linarith
  · rintro rfl
    linarith

/-- From Eq. 12 and Eq. 16, the rain ratio is affine in the fraction
p of light sulfur entering precipitation via the cloud sink. -/
theorem rain_ratio {a b h w q p : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (mix : q * (1+a+a*b) = h+a*w+a*b*w)
    (share : p = a*b/(1+a+a*b)) :
    q * (1+a) = (1-p)*h + (a+p)*w := by
  have pos : 0 < 1+a+a*b := by positivity
  rw [share]
  field_simp
  linear_combination (1+a)*mix

/-- Over the stated endmember, source and A sensitivity ranges,
any event rounding to at least 28 percent requires rain above +6 per mil.
The bound is independent of the date assigned to a July symbol. -/
theorem large_share_rain_floor {a h w p q gas rain : ℝ}
    (ha : 0.48 ≤ a) (hh : 0.9905 ≤ h) (hw : 1.0155 ≤ w)
    (pl : 0.275 ≤ p) (pu : p ≤ 1) (gl : 2.8 ≤ gas)
    (model : q * (1+a) = (1-p)*h + (a+p)*w)
    (obs : 1000 + rain = (1000+gas)*q) :
    6 < rain := by
  have m := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr pu)
  have n := mul_le_mul_of_nonneg_left hw (show 0 ≤ a+p by linarith)
  have r : 1.0032 ≤ q := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+a by linarith)
    linarith
  linarith [mul_le_mul (show 1002.8 ≤ 1000+gas by linarith) r
    (by norm_num : (0:ℝ) ≤ 1.0032) (by linarith : 0 ≤ 1000+gas)]

/-- With no upstream sulfur input during transit, heavy-favoring loss
alone cannot raise residual gas delta. The accumulated heavy hazard can
differ from the light hazard by any nonnegative amount. -/
theorem gas_depletion {light heavy up down : ℝ}
    (order : light ≤ heavy) (gas : 0 < 1000+up)
    (loss : 1000+down = (1000+up) * Real.exp (-heavy) / Real.exp (-light)) :
    down ≤ up := by
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg order)) gas.le
  linarith [loss,
    (div_le_iff₀ (Real.exp_pos (-light))).mpr h]

/-- A positive observed downwind shift requires a minimum source
contrast times source light-sulfur fraction, even allowing cloud loss. -/
theorem source_requirement {up after down source f : ℝ}
    (loss : after ≤ up) (le : f ≤ 1)
    (mix : down = (1-f)*after + f*source) :
    down-up ≤ f*(source-up) := by
  linarith [mul_le_mul_of_nonneg_left loss (sub_nonneg.mpr le)]

/-- With the same remaining light fraction f in two serial collectors,
the second product is offset from the first by residual enrichment.
The equations here are in isotope ratios normalized to the initial feed. -/
theorem two_collectors {f remaining first second : ℝ}
    (one : first*(1-f) = 1-remaining)
    (two : second*f = first*remaining)
    (separate : first^2 ≠ second) :
    f = first * (first-1) / (first^2-second) := by
  apply (eq_div_iff (sub_ne_zero.mpr separate)).mpr
  linear_combination -first*one - two

/-- A third pathway that lies on the segment between two endmembers
is indistinguishable from their mixture on both isotope axes. -/
theorem two_isotope_ambiguity {u v x y t a b : ℝ}
    (one : a = u + t*(x-u)) (two : b = v + t*(y-v))
    (f g : ℝ) :
    ((1-f-g)*u + f*x + g*a, (1-f-g)*v + f*y + g*b) =
    ((1-(f+t*g))*u + (f+t*g)*x, (1-(f+t*g))*v + (f+t*g)*y) := by
  rw [one, two]
  congr 1 <;> ring

/-- Any common aerosol composition, source gas and cloud factor yield
one affine relation between light-isotope share and rain delta. This
does not require the cloud and heterogeneous factors to coincide. -/
theorem common_rain_line {gas aerosol cloud rain p q : ℝ}
    (mix : q = (1-p)*aerosol + p*cloud)
    (obs : 1000 + rain = (1000+gas)*q) :
    rain = ((1000+gas)*aerosol-1000) + ((1000+gas)*(cloud-aerosol))*p := by
  rw [mix] at obs
  linarith

/-- Figure 2, June 6, July 14 and August 12, and Table 2. The
upper bound on July uses the higher of the two date-compatible
filled markers. Even a free intercept and slope require a uniform
rain error exceeding 0.78 per mil. Percentages are rounded to units. -/
theorem three_event_incompatibility {u m p q r e : ℝ}
    (june : p ≤ 0.055)
    (july : 0.275 ≤ q)
    (aug : 0.325 ≤ r) (aug' : r ≤ 0.335)
    (one : 3.217 - e ≤ u+m*p)
    (one' : u+m*p ≤ 3.218 + e)
    (two : u+m*q ≤ 4.408 + e)
    (three : 6.725 - e ≤ u+m*r) :
    0.78 < e := by
  by_cases s : 0 ≤ m
  · have l := mul_le_mul_of_nonneg_left (show 0.22 ≤ q-p by linarith) s
    have h := mul_le_mul_of_nonneg_left (show r-q ≤ 0.06 by linarith) s
    linarith
  · have neg := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge s)
      (show 0 ≤ r-p by linarith)
    -- For a decreasing line, use the upper June reading.
    linarith

end GeoLean.Geochemistry.IsotopeGeochemistry.NewHavenSulfur.SulfurScavenging
