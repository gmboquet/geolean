import Mathlib.Tactic

/-!
# Yangtze linear network and Dongting sediment budget

Yang, Xu, Milliman, Yang, and Wu, *Decline of Yangtze River water and
sediment discharge: Impact from natural and anthropogenic changes*,
Scientific Reports 5, 12581 (2015), DOI `10.1038/srep12581`; original PDF
SHA-256 `7303d329dd4ce26cba8423518d4d9e38fec25620c116f7a0ad87d9f170e9cf0d`.
The source anchors are physical page 10, Eqs. (2)–(4), physical page 11,
Eqs. (5)–(15), and physical page 12, Eqs. (16)–(21) and the unnumbered
ungauged-Dongting closure.

All real decimal literals below denote the exact rational values printed in
the method equations. They are rounded empirical coefficients, not recovered
unrounded fits or dimensionless universal constants. Annual water discharge
`Q` is in km^3/yr, precipitation `P` in mm/yr, and sediment discharge `Q_S`
and Dongting deposition `D` in Mt/yr. Slopes, intercepts, and power-law
prefactors carry the implicit empirical units required by these conventions.
The regressions already absorb area and unit conversion; no additional basin
area factor is introduced.

The network theorem uses only Eqs. (2)–(5) and (7)–(10). The direct Eq. (6)
route remains separate. The sediment maps use each method equation's own
printed precision: in particular Eq. (15) is `0.508 Q^0.937`, not Figure 3's
`0.5075 Q^0.9374`. Positive water bases are explicit for Eqs. (11)–(15), and
positive water-sediment products for Eqs. (20)–(21). The Dongting results are
exact substitutions of Eqs. (16)–(19) and the unnumbered area-ratio closure,
preserving the deposition sign and every intercept.

No regression confidence, causal attribution, stationarity, extrapolation,
nonnegative-deposition, observational-accuracy, supplementary-data replay, or
whole-paper claim is made. Figure 3's notation and p-value discrepancies, the
trailing symbol after Eq. (11)'s p-value, and all source-precision differences
remain unresolved. Real-power positivity is only a property of the declared
empirical maps on their stated domains.
-/

namespace GeoLean.Dynamics.YangtzeSedimentBudget

noncomputable section

/-- Eq. (2): Yichang annual water discharge from precipitation. -/
def yichangWater (precipitation : ℝ) : ℝ :=
  0.7594 * precipitation - 220

/-- Eq. (3): Hanjiang annual water discharge from precipitation. -/
def hanjiangWater (precipitation : ℝ) : ℝ :=
  0.0457 * precipitation - 1.99

/-- Eq. (4): four-rivers-to-Dongting annual water discharge. -/
def fourRiversWater (precipitation : ℝ) : ℝ :=
  0.106 * precipitation + 31.5

/-- Eq. (5): five-rivers-to-Poyang annual water discharge. -/
def fiveRiversWater (precipitation : ℝ) : ℝ :=
  0.100 * precipitation - 43.7

/-- Eq. (6): direct Datong water regression, kept distinct from Eq. (10). -/
def datongWaterDirect (precipitation : ℝ) : ℝ :=
  1.192 * precipitation - 318

/-- Eq. (7): main-stem Yichang to five-channels water routing. -/
def fiveChannelsWater (yichang : ℝ) : ℝ :=
  0.3645 * yichang - 95.2

/-- Eq. (8): Dongting outflow at Chenglingji. -/
def chenglingjiWater (fourRivers fiveChannels : ℝ) : ℝ :=
  1.4292 * (fourRivers + fiveChannels) - 66.7

/-- Eq. (9): Hankou network water discharge. -/
def hankouWater (yichang fiveChannels chenglingji hanjiang : ℝ) : ℝ :=
  1.0841 * (yichang - fiveChannels + chenglingji + hanjiang) - 27.9

/-- Eq. (10): Datong network water discharge. -/
def datongWaterNetwork (hankou fiveRivers : ℝ) : ℝ :=
  1.271 * (hankou + fiveRivers) - 127

/-- Composition of the rounded precipitation and network regressions used in
Eqs. (2)–(5) and (7)–(10). -/
def datongNetworkFromPrecipitation
    (yichangPrecipitation hanjiangPrecipitation fourRiversPrecipitation
      fiveRiversPrecipitation : ℝ) : ℝ :=
  datongWaterNetwork
    (hankouWater
      (yichangWater yichangPrecipitation)
      (fiveChannelsWater (yichangWater yichangPrecipitation))
      (chenglingjiWater
        (fourRiversWater fourRiversPrecipitation)
        (fiveChannelsWater (yichangWater yichangPrecipitation)))
      (hanjiangWater hanjiangPrecipitation))
    (fiveRiversWater fiveRiversPrecipitation)

/-- Exact substitution of the declared rounded Eqs. (2)–(5) and (7)–(10).
This is not a conservation proof or a claim that the fitted relations remain
valid after the calibration period. -/
theorem datong_network_of_rounded_regressions
    (yichangPrecipitation hanjiangPrecipitation fourRiversPrecipitation
      fiveRiversPrecipitation yichang hanjiang fourRivers fiveRivers
      fiveChannels chenglingji hankou datong : ℝ)
    (eq2 : yichang = yichangWater yichangPrecipitation)
    (eq3 : hanjiang = hanjiangWater hanjiangPrecipitation)
    (eq4 : fourRivers = fourRiversWater fourRiversPrecipitation)
    (eq5 : fiveRivers = fiveRiversWater fiveRiversPrecipitation)
    (eq7 : fiveChannels = fiveChannelsWater yichang)
    (eq8 : chenglingji = chenglingjiWater fourRivers fiveChannels)
    (eq9 : hankou = hankouWater yichang fiveChannels chenglingji hanjiang)
    (eq10 : datong = datongWaterNetwork hankou fiveRivers) :
    datong = datongNetworkFromPrecipitation yichangPrecipitation
      hanjiangPrecipitation fourRiversPrecipitation fiveRiversPrecipitation := by
  rw [eq10, eq9, eq8, eq7, eq2, eq3, eq4, eq5]
  rfl

/-- Eq. (11): Yichang water-to-sediment empirical power map. -/
def yichangSediment (water : ℝ) : ℝ :=
  0.0001341 * water ^ (2.444 : ℝ)

/-- Eq. (12): Hanjiang water-to-sediment empirical power map. -/
def hanjiangSediment (water : ℝ) : ℝ :=
  0.00003247 * water ^ (3.3554 : ℝ)

/-- Eq. (13): four-rivers-to-Dongting sediment empirical power map. -/
def fourRiversSediment (water : ℝ) : ℝ :=
  0.00000739 * water ^ (2.80 : ℝ)

/-- Eq. (14): five-rivers-to-Poyang sediment empirical power map. -/
def fiveRiversSediment (water : ℝ) : ℝ :=
  0.00621 * water ^ (1.52 : ℝ)

/-- Eq. (15): direct Datong sediment empirical power map, with the method
equation's printed coefficient precision. -/
def datongDirectSediment (water : ℝ) : ℝ :=
  0.508 * water ^ (0.937 : ℝ)

/-- Eq. (20): Hankou reach water-sediment inflow map. -/
def hankouReachSediment (water sediment : ℝ) : ℝ :=
  5.9598 * (water * sediment) ^ (0.3148 : ℝ)

/-- Eq. (21): Hankou-to-Datong reach water-sediment inflow map. -/
def datongReachSediment (water sediment : ℝ) : ℝ :=
  0.0894 * (water * sediment) ^ (0.6482 : ℝ)

/-- Exact substitution of Eqs. (2)–(6) into Eqs. (11)–(15), retaining the
five direct precipitation-based routes as separate components. -/
theorem direct_sediment_of_water_regressions
    (yichangPrecipitation hanjiangPrecipitation fourRiversPrecipitation
      fiveRiversPrecipitation datongPrecipitation
      yichang hanjiang fourRivers fiveRivers datong
      yichangSedimentDischarge hanjiangSedimentDischarge
      fourRiversSedimentDischarge fiveRiversSedimentDischarge
      datongSedimentDischarge : ℝ)
    (eq2 : yichang = yichangWater yichangPrecipitation)
    (eq3 : hanjiang = hanjiangWater hanjiangPrecipitation)
    (eq4 : fourRivers = fourRiversWater fourRiversPrecipitation)
    (eq5 : fiveRivers = fiveRiversWater fiveRiversPrecipitation)
    (eq6 : datong = datongWaterDirect datongPrecipitation)
    (eq11 : yichangSedimentDischarge = yichangSediment yichang)
    (eq12 : hanjiangSedimentDischarge = hanjiangSediment hanjiang)
    (eq13 : fourRiversSedimentDischarge = fourRiversSediment fourRivers)
    (eq14 : fiveRiversSedimentDischarge = fiveRiversSediment fiveRivers)
    (eq15 : datongSedimentDischarge = datongDirectSediment datong) :
    yichangSedimentDischarge =
        yichangSediment (yichangWater yichangPrecipitation) ∧
      hanjiangSedimentDischarge =
        hanjiangSediment (hanjiangWater hanjiangPrecipitation) ∧
      fourRiversSedimentDischarge =
        fourRiversSediment (fourRiversWater fourRiversPrecipitation) ∧
      fiveRiversSedimentDischarge =
        fiveRiversSediment (fiveRiversWater fiveRiversPrecipitation) ∧
      datongSedimentDischarge =
        datongDirectSediment (datongWaterDirect datongPrecipitation) := by
  exact ⟨by rw [eq11, eq2], by rw [eq12, eq3], by rw [eq13, eq4],
    by rw [eq14, eq5], by rw [eq15, eq6]⟩

/-- Eq. (11) is strictly positive for a positive water-discharge base. -/
theorem yichang_sediment_positive (water : ℝ) (waterPositive : 0 < water) :
    0 < yichangSediment water := by
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos waterPositive _)

/-- Eq. (12) is strictly positive for a positive water-discharge base. -/
theorem hanjiang_sediment_positive (water : ℝ) (waterPositive : 0 < water) :
    0 < hanjiangSediment water := by
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos waterPositive _)

/-- Eq. (13) is strictly positive for a positive water-discharge base. -/
theorem four_rivers_sediment_positive (water : ℝ) (waterPositive : 0 < water) :
    0 < fourRiversSediment water := by
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos waterPositive _)

/-- Eq. (14) is strictly positive for a positive water-discharge base. -/
theorem five_rivers_sediment_positive (water : ℝ) (waterPositive : 0 < water) :
    0 < fiveRiversSediment water := by
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos waterPositive _)

/-- Eq. (15) is strictly positive for a positive water-discharge base. -/
theorem datong_direct_sediment_positive (water : ℝ) (waterPositive : 0 < water) :
    0 < datongDirectSediment water := by
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos waterPositive _)

/-- Eq. (20) is strictly positive when its printed product base is positive. -/
theorem hankou_reach_sediment_positive (water sediment : ℝ)
    (productPositive : 0 < water * sediment) :
    0 < hankouReachSediment water sediment := by
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos productPositive _)

/-- Eq. (21) is strictly positive when its printed product base is positive. -/
theorem datong_reach_sediment_positive (water sediment : ℝ)
    (productPositive : 0 < water * sediment) :
    0 < datongReachSediment water sediment := by
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos productPositive _)

/-- All five direct water-to-sediment maps are positive on positive bases. -/
theorem direct_sediment_maps_positive
    (yichang hanjiang fourRivers fiveRivers datong : ℝ)
    (yichangPositive : 0 < yichang) (hanjiangPositive : 0 < hanjiang)
    (fourRiversPositive : 0 < fourRivers) (fiveRiversPositive : 0 < fiveRivers)
    (datongPositive : 0 < datong) :
    0 < yichangSediment yichang ∧ 0 < hanjiangSediment hanjiang ∧
      0 < fourRiversSediment fourRivers ∧ 0 < fiveRiversSediment fiveRivers ∧
        0 < datongDirectSediment datong := by
  exact ⟨yichang_sediment_positive yichang yichangPositive,
    hanjiang_sediment_positive hanjiang hanjiangPositive,
    four_rivers_sediment_positive fourRivers fourRiversPositive,
    five_rivers_sediment_positive fiveRivers fiveRiversPositive,
    datong_direct_sediment_positive datong datongPositive⟩

/-- Positivity after exact substitution of the direct water regressions. The
hypotheses constrain only the mathematical domains, not calibration ranges or
observed annual inputs. -/
theorem direct_sediment_precipitation_composites_positive
    (yichangPrecipitation hanjiangPrecipitation fourRiversPrecipitation
      fiveRiversPrecipitation datongPrecipitation : ℝ)
    (yichangPositive : 0 < yichangWater yichangPrecipitation)
    (hanjiangPositive : 0 < hanjiangWater hanjiangPrecipitation)
    (fourRiversPositive : 0 < fourRiversWater fourRiversPrecipitation)
    (fiveRiversPositive : 0 < fiveRiversWater fiveRiversPrecipitation)
    (datongPositive : 0 < datongWaterDirect datongPrecipitation) :
    0 < yichangSediment (yichangWater yichangPrecipitation) ∧
      0 < hanjiangSediment (hanjiangWater hanjiangPrecipitation) ∧
      0 < fourRiversSediment (fourRiversWater fourRiversPrecipitation) ∧
      0 < fiveRiversSediment (fiveRiversWater fiveRiversPrecipitation) ∧
        0 < datongDirectSediment (datongWaterDirect datongPrecipitation) := by
  exact direct_sediment_maps_positive _ _ _ _ _ yichangPositive hanjiangPositive
    fourRiversPositive fiveRiversPositive datongPositive

/-- Eq. (16): five-channels sediment routing, including its negative intercept. -/
def fiveChannelsSediment (yichangSedimentDischarge : ℝ) : ℝ :=
  0.2339 * yichangSedimentDischarge - 23.4

/-- Unnumbered closure following Eq. (19): ungauged Dongting sediment supply. -/
def ungaugedDongtingSediment (fourRiversSedimentDischarge : ℝ) : ℝ :=
  0.148 * fourRiversSedimentDischarge

/-- Eq. (18): total sediment input to Dongting. -/
def intoDongtingSediment (fiveChannels fourRivers ungauged : ℝ) : ℝ :=
  fiveChannels + fourRivers + ungauged

/-- Eq. (19): empirical Dongting deposition, including its negative intercept. -/
def dongtingDeposition (intoDongting : ℝ) : ℝ :=
  0.9572 * intoDongting - 20.4

/-- Eq. (18) with the unnumbered `0.148` closure substituted exactly. -/
theorem into_dongting_ungauged_closure
    (fiveChannels fourRivers ungauged intoDongting : ℝ)
    (ungaugedClosure : ungauged = ungaugedDongtingSediment fourRivers)
    (inputBudget : intoDongting =
      intoDongtingSediment fiveChannels fourRivers ungauged) :
    intoDongting = fiveChannels + 1.148 * fourRivers := by
  rw [inputBudget, ungaugedClosure]
  unfold intoDongtingSediment ungaugedDongtingSediment
  ring

/-- Eqs. (17)–(18) imply that deposition and outflow sum to total input. -/
theorem dongting_deposition_plus_outflow
    (intoDongting deposition chenglingji : ℝ)
    (outflowBudget : chenglingji = intoDongting - deposition) :
    deposition + chenglingji = intoDongting := by
  rw [outflowBudget]
  ring

/-- Exact Dongting outflow reduction from Eqs. (17)–(19) and the ungauged
closure. The residual multiplier is `1 - 0.9572 = 0.0428`, and the outflow
intercept is `+20.4` after subtracting deposition. -/
theorem chenglingji_budget_closure
    (fiveChannels fourRivers ungauged intoDongting deposition chenglingji : ℝ)
    (ungaugedClosure : ungauged = ungaugedDongtingSediment fourRivers)
    (inputBudget : intoDongting =
      intoDongtingSediment fiveChannels fourRivers ungauged)
    (depositionRegression : deposition = dongtingDeposition intoDongting)
    (outflowBudget : chenglingji = intoDongting - deposition) :
    chenglingji = 0.0428 * (fiveChannels + 1.148 * fourRivers) + 20.4 := by
  have inputClosure : intoDongting = fiveChannels + 1.148 * fourRivers :=
    into_dongting_ungauged_closure fiveChannels fourRivers ungauged intoDongting
      ungaugedClosure inputBudget
  rw [outflowBudget, depositionRegression, inputClosure]
  unfold dongtingDeposition
  ring

/-- The same Dongting reduction after substituting Eq. (16), without deleting
its `-23.4` intercept or changing the `+20.4` deposition-subtraction term. -/
theorem chenglingji_budget_with_five_channels
    (yichangSedimentDischarge fiveChannels fourRivers ungauged intoDongting
      deposition chenglingji : ℝ)
    (eq16 : fiveChannels = fiveChannelsSediment yichangSedimentDischarge)
    (ungaugedClosure : ungauged = ungaugedDongtingSediment fourRivers)
    (inputBudget : intoDongting =
      intoDongtingSediment fiveChannels fourRivers ungauged)
    (depositionRegression : deposition = dongtingDeposition intoDongting)
    (outflowBudget : chenglingji = intoDongting - deposition) :
    chenglingji = 0.0428 *
      ((0.2339 * yichangSedimentDischarge - 23.4) + 1.148 * fourRivers) +
        20.4 := by
  rw [chenglingji_budget_closure fiveChannels fourRivers ungauged intoDongting
    deposition chenglingji ungaugedClosure inputBudget depositionRegression
    outflowBudget, eq16]
  unfold fiveChannelsSediment
  rfl

#print axioms datong_network_of_rounded_regressions
#print axioms direct_sediment_of_water_regressions
#print axioms yichang_sediment_positive
#print axioms hanjiang_sediment_positive
#print axioms four_rivers_sediment_positive
#print axioms five_rivers_sediment_positive
#print axioms datong_direct_sediment_positive
#print axioms hankou_reach_sediment_positive
#print axioms datong_reach_sediment_positive
#print axioms direct_sediment_maps_positive
#print axioms direct_sediment_precipitation_composites_positive
#print axioms into_dongting_ungauged_closure
#print axioms dongting_deposition_plus_outflow
#print axioms chenglingji_budget_closure
#print axioms chenglingji_budget_with_five_channels

end

end GeoLean.Dynamics.YangtzeSedimentBudget
