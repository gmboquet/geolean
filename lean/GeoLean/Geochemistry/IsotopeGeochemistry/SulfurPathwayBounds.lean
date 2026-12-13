import GeoLean.Geochemistry.IsotopeGeochemistry.NewHavenSulfur
import GeoLean.Geochemistry.IsotopeGeochemistry.IsotopeInventories

/-! # Inference of atmospheric sulfur oxidation and a pre-existing aerosol

Rate coefficients act on light sulfur, with a common scavenging coefficient
for both isotopes. Comparisons between samples assume a single reference.
The scope of a constant-coefficient box is the prescribed time interval. -/

namespace GeoLean.Geochemistry.IsotopeGeochemistry.SulfurPathwayBounds

open Set GeoLean.Geochemistry.SulfurOxidationInversion

/-- A constant source and nonfractionating loss with a possibly nonzero
initial stock. Apply to each sulfur isotope separately. -/
theorem initial_inventory (stock : ℝ → ℝ) {k source initial T t : ℝ}
    (hk : 0 < k) (start : stock 0 = initial) (cont : ContinuousOn stock (Icc 0 T))
    (law : ∀ u ∈ Ico 0 T, HasDerivWithinAt stock (-k * stock u + source) (Ici u) u)
    (time : t ∈ Icc 0 T) :
    stock t = initial * Real.exp (-(k*t)) + source/k * (1 - Real.exp (-(k*t))) := by
  have offset := GeoLean.Dynamics.FirstOrderBalance.affine_solution
    (fun u => stock u - initial) k (source - k*initial) T hk.ne'
    (by simp [start]) (cont.sub continuousOn_const)
    (by
      intro u hu
      convert (law u hu).sub_const initial using 1
      ring) t time
  dsimp only at offset
  field_simp [hk.ne'] at offset ⊢
  linarith

/-- Nonfractionating removal from the measured standing aerosol does not
change its delta. The concentrations are distinct from the removal fluxes. -/
theorem removed_delta (aerosol : SulfurAmounts) (k standard : ℝ) (hk : 0 < k) :
    (SulfurAmounts.mk (k*aerosol.light) (k*aerosol.heavy)).relativeTo standard =
      aerosol.relativeTo standard := by
  simp only [SulfurAmounts.relativeTo, SulfurAmounts.ratio, mul_div_mul_left _ _ hk.ne']

/-- The steady box uses constant production and a common removal coefficient.
Combine both isotope balances with the observed standing inventories. -/
theorem odds_from_stocks {gas aerosol : SulfurAmounts} {h w H W k standard : ℝ}
    (gl : 0 < gas.light) (gh : 0 < gas.heavy) (std : 0 < standard)
    (ph : 0 < H) (nw : 0 ≤ W) (pk : 0 < k) (sep : h ≠ w)
    (l : (H + W)*gas.light - k*aerosol.light = 0)
    (r : (H*h + W*w)*gas.heavy - k*aerosol.heavy = 0) :
    W / H = aerosolOdds h w (gas.relativeTo standard) (aerosol.relativeTo standard) := by
  have balance : AerosolBalance gas
      ⟨k*aerosol.light, k*aerosol.heavy⟩ H W h w :=
    ⟨(sub_eq_zero.mp l).symm, (sub_eq_zero.mp r).symm⟩
  simpa only [removed_delta aerosol k standard pk] using
    aerosol_odds_from_balances gl gh std ph nw sep balance

/-- The old-stock share is measured on a light-sulfur basis. The retained
isotope ratio weights this share, not the elapsed fraction of time. -/
theorem observed_ratio {old fresh oldRatio freshRatio light heavy : ℝ}
    (amount : light = old + fresh) (positive : 0 < light)
    (labels : heavy = old * oldRatio + fresh * freshRatio) :
    heavy / light = (old/light) * oldRatio + (1-old/light) * freshRatio := by
  field_simp [positive.ne']
  linear_combination labels - freshRatio * amount

/-- If the initial ratio is unknown, any nonnegative source ratio can be
hidden in a finite positive observation by a sufficiently large retained share. -/
theorem unknown_initial_ratio {seen formed : ℝ} (hs : 0 < seen) (hf : 0 ≤ formed) :
    ∃ retained initial : ℝ, 0 < retained ∧ retained < 1 ∧ 0 < initial ∧
      seen = retained * initial + (1-retained) * formed := by
  let r := (seen + formed) / (2*seen + formed)
  have pos : 0 < 2*seen + formed := by linarith
  have rp : 0 < r := div_pos (by linarith) pos
  have ru : r < 1 := (div_lt_one pos).mpr (by linarith)
  refine ⟨r, (seen - (1-r)*formed)/r, rp, ru, div_pos ?_ rp, ?_⟩
  · have e : (seen - (1-r)*formed) * (2*seen + formed) = 2*seen^2 := by
      unfold r
      field_simp [pos.ne']
      ring
    exact pos_of_mul_pos_left (by rw [e]; positivity) pos.le
  · rw [mul_div_cancel₀ _ rp.ne']
    ring

/-- With a known lower bound for inherited aerosol, an apparent light
product requires a minimum inherited fraction when all local pathways are heavy. -/
theorem minimum_retained {m r old lower fresh floor : ℝ}
    (share : r ∈ Icc (0 : ℝ) 1) (hOld : lower ≤ old) (hFresh : floor ≤ fresh)
    (sep : lower < floor) (mix : m = r*old + (1-r)*fresh) :
    (floor-m)/(floor-lower) ≤ r := by
  apply (div_le_iff₀ (sub_pos.mpr sep)).mpr
  linarith [mul_le_mul_of_nonneg_left hOld share.1,
    mul_le_mul_of_nonneg_left hFresh (sub_nonneg.mpr share.2)]

/-- Necessary and sufficient condition for a given rate ratio to be
compatible with a closed interval of observed product/feed ratios. -/
theorem odds_box {h w lo hi a : ℝ} (ha : 0 ≤ a) (l : lo < w) (u : hi < w) :
    (h + a*w)/(1+a) ∈ Icc lo hi ↔ a ∈ Icc ((lo-h)/(w-lo)) ((hi-h)/(w-hi)) := by
  have d : 0 < 1+a := by linarith
  simp only [mem_Icc, le_div_iff₀ d, div_le_iff₀ d,
    div_le_iff₀ (sub_pos.mpr l), le_div_iff₀ (sub_pos.mpr u)]
  constructor <;> rintro ⟨a₁,a₂⟩ <;> constructor <;> linarith

/-- If the two independent errors on gas and sulfate in each New Haven row
are bounded by e in per mille, sharing a single amplification needs this much
error. A common multiplicative calibration cancels instead. -/
theorem common_ratio_threshold {augGas augAero octGas octAero e : ℝ}
    (augG : |augGas-3.4| ≤ e) (augA : |augAero-4| ≤ e)
    (octG : |octGas-3| ≤ e) (octA : |octAero-3.1| ≤ e)
    (common : relativeAlpha augGas augAero = relativeAlpha octGas octAero) :
    25073/200675 ≤ e := by
  by_contra! near
  obtain ⟨la,ua⟩ := abs_le.mp augG
  obtain ⟨lb,ub⟩ := abs_le.mp augA
  obtain ⟨lc,uc⟩ := abs_le.mp octG
  obtain ⟨ld,ud⟩ := abs_le.mp octA
  have a : 20071 / 20064 < relativeAlpha augGas augAero := by
    exact (lt_div_iff₀ (by linarith : 0 < 1000 + augGas)).mpr (by linarith)
  have b : relativeAlpha octGas octAero < 20071 / 20064 := by
    exact (div_lt_iff₀ (by linarith : 0 < 1000 + octGas)).mpr (by linarith)
  exact (lt_irrefl _) (a.trans (common.symm ▸ b))

theorem common_ratio_attained :
    let e : ℝ := 25073/200675
    relativeAlpha (3.4+e) (4-e) = 20071/20064 ∧
    relativeAlpha (3-e) (3.1+e) = 20071/20064 := by
  norm_num [relativeAlpha]

/-- Compare in-cloud to aerosol heterogeneous oxidation directly from
the rain share. No division by the estimated cloud flux is needed. -/
theorem cloud_competes {a b p : ℝ} (ha : 0 < a)
    (rain : p*(1+a+a*b) = a*b) (below : p < 1) :
    1 ≤ b ↔ a/(1+2*a) ≤ p := by
  rw [div_le_iff₀ (by linarith : 0 < 1+2*a)]
  have pos := mul_pos ha (sub_pos.mpr below)
  constructor
  · intro h
    linarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
  · intro h
    by_contra! h'
    linarith [mul_pos pos (sub_pos.mpr h')]

/-- Table 2. Even allowing the two zeros to hide signed estimates,
an 11% displayed mean forces a combined deficit of at least 13 points. -/
theorem clipped_mean {positive clipped : ℝ}
    (roundedNine : 144 - 9/2 ≤ positive)
    (mean : (positive+clipped)/11 ≤ 11.5) :
    clipped ≤ -13 := by linarith

/-- Within the reported range for A, even a 24% rain share cannot
make direct cloud oxidation as fast as the aerosol heterogeneous pathway. -/
theorem small_cloud_share {a b p : ℝ} (range : 0.48 ≤ a)
    (rain : p*(1+a+a*b) = a*b) (small : p ≤ 0.24) : b < 1 := by
  by_contra! large
  have req := (cloud_competes (by linarith : 0 < a) rain (by linarith)).mp large
  have bound := (div_le_iff₀ (by linarith : 0 < 1+2*a)).mp (req.trans small)
  linarith

/-- Use the lower OH coefficient at 25 °C allowing two quoted errors in
each fitted coefficient of Harris et al. (2013). Both New Haven boxes
remain outside even after allowing ±0.25 per mille on each assay. -/
theorem revised_lab_incompatible {gas aerosol h w a : ℝ}
    (observed : (|gas-3.4| ≤ 0.25 ∧ |aerosol-4| ≤ 0.25) ∨
      (|gas-3| ≤ 0.25 ∧ |aerosol-3.1| ≤ 0.25))
    (oh : 1.00829 ≤ h) (peroxide : 1.00829 ≤ w) (rate : 0 ≤ a) :
    relativeAlpha gas aerosol < (h + a*w)/(1+a) := by
  have lb : (1.00829 : ℝ) ≤ (h + a*w)/(1+a) :=
    (le_div_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith [mul_le_mul_of_nonneg_left peroxide rate])
  apply lt_of_lt_of_le _ lb
  rcases observed with ⟨g,s⟩ | ⟨g,s⟩
  all_goals
    obtain ⟨glo,ghi⟩ := abs_le.mp g
    obtain ⟨slo,shi⟩ := abs_le.mp s
    exact (div_lt_iff₀ (by linarith : 0 < 1000+gas)).mpr (by linarith)

/-- Two tracers with an unknown primary source sulfur signature.
The fraction p from the oxygen budget and the primary sulfur signature
chosen here reproduce both observations at any fixed secondary composition. -/
theorem two_tracer_solution {primaryO secondaryO oxygen sulfur secondaryS : ℝ}
    (lo : secondaryO < oxygen) (hi : oxygen < primaryO) :
    let p := (oxygen-secondaryO)/(primaryO-secondaryO)
    let primaryS := (sulfur-(1-p)*secondaryS)/p
    0 < p ∧ p < 1 ∧ oxygen = p*primaryO + (1-p)*secondaryO ∧
      sulfur = p*primaryS + (1-p)*secondaryS := by
  intro p primaryS
  have denom := sub_pos.mpr (lo.trans hi)
  have hp : 0 < p := div_pos (sub_pos.mpr lo) denom
  refine ⟨hp, (div_lt_one denom).mpr (by linarith), ?_, ?_⟩
  · unfold p
    field_simp [denom.ne']
    ring
  · unfold primaryS
    rw [mul_div_cancel₀ _ hp.ne']
    ring

/-- Conditional two-tracer inversion when primary sulfur shares the gas
signature. S is the per mille product/feed excess, O is the oxygen delta. -/
theorem matched_primary {S O a b c p x h w : ℝ}
    (sulfur : S = (1-p)*(h+(w-h)*x))
    (oxygen : O = p*c + (1-p)*(a+(b-a)*x))
    (sep : (c-O)*(w-h)+S*(b-a) ≠ 0) :
    x = (S*(c-a)-(c-O)*h)/((c-O)*(w-h)+S*(b-a)) := by
  apply (eq_div_iff sep).mpr
  rw [sulfur, oxygen]
  ring

end GeoLean.Geochemistry.IsotopeGeochemistry.SulfurPathwayBounds
