import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Competing hydrocarbon cracking channels and the sulfur budget for thiadiamondoid proxies in
oils.
-/

namespace GeoLean.Geochemistry.XiaoMolecularChecks

/-- Chapter 11 of Xiao (2001). For two irreversible first-order
    channels with constant rates, the integrated product of each channel
    is its share of the common reacted amount. Feed and product amounts
    use the same conserved basis. -/
theorem competing_cracking_channels {feed firstRate secondRate time : ℝ}
    (feedNonnegative : 0 ≤ feed) (firstNonnegative : 0 ≤ firstRate)
    (secondNonnegative : 0 ≤ secondRate) (positiveTotal : 0 < firstRate + secondRate)
    (timeNonnegative : 0 ≤ time) :
    let remaining := feed * Real.exp (-(firstRate + secondRate) * time)
    let firstProduct := firstRate / (firstRate + secondRate) * (feed - remaining)
    let secondProduct := secondRate / (firstRate + secondRate) * (feed - remaining)
    0 ≤ firstProduct ∧ 0 ≤ secondProduct ∧ remaining + firstProduct + secondProduct = feed ∧
      secondRate * firstProduct = firstRate * secondProduct := by
  dsimp only
  have exponent : -(firstRate + secondRate) * time ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr positiveTotal.le) timeNonnegative
  have retained : Real.exp (-(firstRate + secondRate) * time) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr exponent
  have reacted : 0 ≤ feed - feed * Real.exp (-(firstRate + secondRate) * time) := by
    have bound := mul_le_mul_of_nonneg_left retained feedNonnegative
    linarith
  refine ⟨mul_nonneg (div_nonneg firstNonnegative positiveTotal.le) reacted,
    mul_nonneg (div_nonneg secondNonnegative positiveTotal.le) reacted, ?_, ?_⟩
  · field_simp
    ring
  · ring

/-- Wei et al. (2012). A proxy response proportional to reaction extent
    with an independently bounded positive net yield gives a conditional
    enclosure of extent. Calibrated yield includes any preservation and
    dilution correction on the declared sample basis. -/
theorem extent_bounds_from_proxy {observed extent yield lowerYield upperYield : ℝ}
    (extentNonnegative : 0 ≤ extent) (positiveLower : 0 < lowerYield)
    (lower : lowerYield ≤ yield) (upper : yield ≤ upperYield)
    (proxy : observed = yield * extent) :
    observed / upperYield ≤ extent ∧ extent ≤ observed / lowerYield := by
  constructor
  · apply (div_le_iff₀ (positiveLower.trans_le (lower.trans upper))).mpr
    rw [proxy, mul_comm extent]
    exact mul_le_mul_of_nonneg_right upper extentNonnegative
  · apply (le_div_iff₀ positiveLower).mpr
    rw [proxy, mul_comm extent]
    exact mul_le_mul_of_nonneg_right lower extentNonnegative

end GeoLean.Geochemistry.XiaoMolecularChecks

namespace GeoLean.Geochemistry.XiaoMolecularDerivations

/-- Table 2 of Wei et al. (2012), p. 61, in printed sample order, ppm per mass
of oil. Columns are (low-volatility sum, total). Uncertain TSR designations
do not belong to either conventional comparison group. -/
private def unaltered : List (ℕ × ℕ) :=
  [(16,98), (14,71), (7,41), (22,120), (16,82), (0,0), (0,0), (2,4), (2,4),
   (0,2), (14,35), (17,49), (14,29), (27,44)]
private def altered : List (ℕ × ℕ) :=
  [(60,237), (58,241), (43,180), (296,1527), (149,739), (685,1745), (203,300),
   (166,222), (199,312)]
private def uncertain : List (ℕ × ℕ) := [(61,334), (41,195), (0,5), (83,241), (20,58)]

theorem thiadiamondoid_table2 :
    (∀ p ∈ unaltered, p.1 ≤ 27 ∧ p.2 ≤ 120) ∧
    (∀ p ∈ altered, 43 ≤ p.1 ∧ 180 ≤ p.2) ∧
    (uncertain.filter (fun p => decide (30 < p.1 ∧ 150 < p.2))).length = 3 := by
  decide

/-- Sulfur inventory for the retained proxy, in moles of sulfur atoms, on one
control mass. Converting a sulfate-S consumption extent to destruction-corrected
proxy production requires an independently calibrated sulfur yield. The amount
lost/exported and the initial non-TSR background are both explicit. -/
theorem thiadiamondoid_sulfur_budget {initial measured loss other extent : ℝ}
    (otherNonnegative : 0 ≤ other) (lossNonnegative : 0 ≤ loss)
    (sulfurBalance : initial + extent = measured + loss + other) :
    measured - initial ≤ extent := by linarith

#print axioms thiadiamondoid_table2
#print axioms thiadiamondoid_sulfur_budget

end GeoLean.Geochemistry.XiaoMolecularDerivations

namespace GeoLean.Geochemistry.XiaoMolecularDerivations

/-- Two competing first-order irreversible reactions. Each thermal stage uses
its own rates in inverse time and its own positive exposure. The residual feed
is order independent, while the cumulative yield of channel one remembers
which stage acted first. This formula uses the conserved basis of
`competing_cracking_channels` and no feed addition between stages. -/
theorem thermal_stage_order
    {feed a b c d s t : ℝ}
    (positive : 0 < feed) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (aTotal : 0 < a+b) (bTotal : 0 < c+d) (sPos : 0 < s) (tPos : 0 < t)
    (selectivity : c * b < a * d) :
    let u := Real.exp (-(a+b)*s)
    let v := Real.exp (-(c+d)*t)
    let firstA := fun m : ℝ => a/(a+b)*(m-m*u)
    let firstB := fun m : ℝ => c/(c+d)*(m-m*v)
    let excess := (firstA feed + firstB (feed*u)) - (firstB feed + firstA (feed*v))
    feed*u*v = feed*v*u ∧
    excess = feed*(1-u)*(1-v)*(a/(a+b)-c/(c+d)) ∧ 0 < excess ∧
    0 ≤ a/(a+b) ∧ a/(a+b) ≤ 1 ∧ 0 ≤ c/(c+d) ∧ c/(c+d) ≤ 1 := by
  dsimp only
  have split : 0 < a/(a+b)-c/(c+d) := by
    exact sub_pos.mpr ((div_lt_div_iff₀ bTotal aTotal).2 (by linarith))
  have u : 0 < 1 - Real.exp (-(a+b)*s) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos aTotal) sPos
  have v : 0 < 1 - Real.exp (-(c+d)*t) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos bTotal) tPos
  refine ⟨by ring, by ring, ?_, div_nonneg a0 aTotal.le, (div_le_one aTotal).2 (by linarith),
    div_nonneg c0 bTotal.le, (div_le_one bTotal).2 (by linarith)⟩
  linarith [mul_pos (mul_pos (mul_pos positive u) v) split]

/-- Ch. 11, p. 398, Table 1. Both G2 values for ethane C–H are at least
102.6 kcal/mol before rounding. Compare to the ATcT 298.15 K gas reference,
in kJ/mol, conditional on the same thermochemical convention. -/
theorem ethane_g2_reference_gap {printed calculation reference : ℝ}
    (method : printed = 102.6 ∨ printed = 102.7)
    (rounding : |calculation - printed| ≤ 0.05)
    (atct : |reference - 421.77| ≤ 0.26) :
    1.68 < calculation - reference / 4.184 := by
  rw [lt_sub_comm, div_lt_iff₀ (by norm_num : (0 : ℝ) < 4.184)]
  rcases method with rfl|rfl <;> linarith [(abs_le.mp rounding).1, (abs_le.mp atct).2]

/-- The 30 ppm rule remains separating over the two labelled groups under
any additive perturbation smaller than 3 ppm, including reporting error.
This is a sharp strict-separation radius because Table 2 contains (27,44). -/
theorem thiadiamondoid_low_volatility_margin :
    (∀ p ∈ unaltered, ∀ v : ℝ, |v - p.1| < 3 → v < 30) ∧
    (∀ p ∈ altered, ∀ v : ℝ, |v - p.1| < 3 → 30 < v) ∧
    (∃ p ∈ unaltered, |(30 : ℝ) - p.1| = 3) := by
  refine ⟨?_, ?_, ⟨(27,44), by decide, by norm_num⟩⟩
  · intro p member v uncertainty
    have hi : (p.1 : ℝ) ≤ 27 := by exact_mod_cast (thiadiamondoid_table2.1 p member).1
    linarith [(abs_lt.mp uncertainty).2]
  · intro p member v uncertainty
    have lo : (43 : ℝ) ≤ p.1 := by exact_mod_cast (thiadiamondoid_table2.2.1 p member).1
    linarith [(abs_lt.mp uncertainty).1]

/-- Even with no external sulfur addition after the initial inventory,
arbitrarily large sulfate consumption can fit the same retained proxy increment
if the net yield has no positive lower bound. The unretained fraction goes
to the other sulfur products. No finite feed inventory is imposed here. -/
theorem thiadiamondoid_unbounded_extent
    {initial measured : ℝ} (increase : initial < measured) (limit : ℝ) :
    ∃ extent yield other : ℝ, limit < extent ∧ 0 < extent ∧
      0 < yield ∧ yield ≤ 1 ∧ 0 ≤ other ∧
      measured - initial = yield * extent ∧ initial + extent = measured + other := by
  let extent := measured - initial + |limit| + 1
  have pos : 0 < extent := by unfold extent; linarith [abs_nonneg limit]
  have hi : measured - initial ≤ extent := by unfold extent; linarith [abs_nonneg limit]
  refine ⟨extent, (measured-initial)/extent, extent-(measured-initial), ?_, pos,
    div_pos (sub_pos.mpr increase) pos, (div_le_one pos).2 hi, sub_nonneg.mpr hi,
    (div_mul_cancel₀ _ pos.ne').symm, by ring⟩
  unfold extent
  linarith [le_abs_self limit]

#print axioms thermal_stage_order
#print axioms ethane_g2_reference_gap
#print axioms thiadiamondoid_low_volatility_margin
#print axioms thiadiamondoid_unbounded_extent

end GeoLean.Geochemistry.XiaoMolecularDerivations

/-! Proxy sulfur inventories and assay limits for thermochemical sulfate reduction. -/
namespace GeoLean.Geochemistry.MolecularKinetics.OrganicReactions

open GeoLean.Geochemistry.XiaoMolecularChecks

/-- All quantities here are moles of S per common reference parcel.
The retained proxy sulfur P is bounded by pLo and pHi. Its nonlocal and
pre-existing part I lies in [iLo,iHi]. The yield includes retention.
The sulfate pool is closed to further sulfate entry or exit. -/
theorem fractional_extent {Q R X P I pLo pHi iLo iHi y yLo yHi : ℝ}
    (feed : 0 < Q) (remaining : 0 ≤ R) (consumed : 0 ≤ X)
    (balance : Q = R + X) (proxy : P = I + y*X)
    (pl : pLo ≤ P) (ph : P ≤ pHi) (il : iLo ≤ I) (ih : I ≤ iHi)
    (yp : 0 < yLo) (yl : yLo ≤ y) (yh : y ≤ yHi) :
    max 0 ((pLo-iHi)/yHi/Q) ≤ X/Q ∧ X/Q ≤ min 1 ((pHi-iLo)/yLo/Q) := by
  have e := extent_bounds_from_proxy (observed := P-I)
    consumed yp yl yh (by linarith)
  refine ⟨max_le (div_nonneg consumed feed.le) ?_,
    le_min ((div_le_one feed).mpr (by linarith)) ?_⟩
  · exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (sub_le_sub pl ih)
        (yp.le.trans (yl.trans yh))).trans e.1) feed.le
  · exact div_le_div_of_nonneg_right
      (e.2.trans (div_le_div_of_nonneg_right (sub_le_sub ph il) yp.le)) feed.le

/-- Fixed positive formation yield, unknown proxy import and proxy loss.
For every feasible extent, nonnegative sulfur inventories can match the
same proxy result. Imports and losses need not both be positive. -/
theorem open_proxy_budget {Q P y X : ℝ}
    (p : 0 ≤ P) (lo : 0 < y) (hi : y ≤ 1) (x : 0 ≤ X) (limit : X ≤ Q) :
    ∃ R I L other : ℝ, 0 ≤ R ∧ 0 ≤ I ∧ 0 ≤ L ∧ L ≤ y*X ∧ 0 ≤ other ∧ I*L = 0 ∧
      R + X = Q ∧ P + L = I + y*X ∧ Q + I = R + P + L + other := by
  have h : 0 ≤ X-y*X := by nlinarith
  rcases le_total (y*X) P with hle | hge
  · refine ⟨Q-X, P-y*X, 0, X-y*X, sub_nonneg.mpr limit,
      sub_nonneg.mpr hle, le_rfl, mul_nonneg lo.le x, h, ?_, ?_, ?_, ?_⟩ <;> ring
  · refine ⟨Q-X, 0, y*X-P, X-y*X, sub_nonneg.mpr limit, le_rfl,
      sub_nonneg.mpr hge, sub_le_self _ p, h, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Whenever the measured two- and three-cage panels are fully included
in the low-volatility panel, adding the selected one-cage mass cannot
decrease their sum. -/
theorem subset_mass {one two three low : ℝ}
    (nonneg : 0 ≤ one) (account : low = one + two + three) :
    two + three ≤ low := by linarith

/-- Wei et al., Table 2. All three deficits survive rounding. -/
theorem printed_deficits {cL c2 c3 nL n2 n3 bL b2 b3 : ℝ}
    (hc : cL ≤ 14.5) (hc2 : 16.5 ≤ c2) (hc3 : 0 ≤ c3)
    (hn : nL ≤ 27.5) (hn2 : 26.5 ≤ n2) (hn3 : 3.5 ≤ n3)
    (hb : bL ≤ 166.5) (hb2 : 72.5 ≤ b2) (hb3 : 94.5 ≤ b3) :
    2 ≤ c2+c3-cL ∧ 2.5 ≤ n2+n3-nL ∧ 0.5 ≤ b2+b3-bL := by
  constructor
  · linarith
  · constructor <;> linarith

/-- Even after the missing larger cages are restored, a strict positive
call from a measured subset remains positive at sufficient recovery.
The multiplier converts a reported lower bound to a true lower bound. -/
theorem subset_screen {reported gain measured rest cut : ℝ}
    (pos : 0 < reported) (g : cut/reported < gain)
    (support : gain*reported ≤ measured) (other : 0 ≤ rest) :
    cut < measured + rest := by
  linarith [(div_lt_iff₀ pos).mp g]

/-- Tarim ZG46 in the manuscript, Table 2 precision. Exact 9:1 mass
mixing on a common oil mass basis overpredicts the measured one-cage sum. -/
theorem mixing_gap {light heavy observed : ℝ}
    (l : 18.015 ≤ light) (h : 1936.635 ≤ heavy) (o : observed ≤ 195.795) :
    14.082 ≤ (9*light+heavy)/10-observed := by linarith

end GeoLean.Geochemistry.MolecularKinetics.OrganicReactions

namespace GeoLean.Geochemistry.MolecularKinetics.OrganicReactions.Petroleum

/-- The r-th correction term for a linear temperature ramp.
B = E/R in kelvin. The front factor A and inverse heating rate
are applied outside the primitive. -/
noncomputable def rampTerm (B : ℝ) (r : ℕ) (t : ℝ) :=
  Real.exp (-B/t) * t^(r+2) / B^(r+1)

theorem ramp_derivative {B t : ℝ} (hb : 0 < B) (ht : 0 < t) (r : ℕ) :
    HasDerivAt (rampTerm B r)
      (Real.exp (-B/t) * ((t/B)^r + (r+2 : ℝ)*(t/B)^(r+1))) t := by
  unfold rampTerm
  have d := (((hasDerivAt_const t (-B)).div (hasDerivAt_id' t) ht.ne').exp.mul
    ((hasDerivAt_id' t).pow (r+2))).div_const (B^(r+1))
  convert d using 1
  simp only [show r+2-1 = r+1 by omega, Pi.div_apply, Pi.pow_apply, Nat.cast_add,
    Nat.cast_ofNat, div_pow, pow_succ]
  field_simp
  ring

/-- Consecutive upper and lower antiderivative differences enclose
the definite integral by derivative comparison. -/
theorem ramp_bracket {a b : ℝ} {L U J k l u : ℝ → ℝ}
    (ab : a ≤ b)
    (dl : ∀ t ∈ Set.Icc a b, HasDerivAt L (l t) t)
    (du : ∀ t ∈ Set.Icc a b, HasDerivAt U (u t) t)
    (dj : ∀ t ∈ Set.Icc a b, HasDerivAt J (k t) t)
    (bounds : ∀ t ∈ Set.Icc a b, l t ≤ k t ∧ k t ≤ u t) :
    L b - L a ≤ J b - J a ∧ J b - J a ≤ U b - U a := by
  have compare : ∀ f g : ℝ → ℝ,
      (∀ t ∈ Set.Icc a b, HasDerivAt f (g t) t) →
      (∀ t ∈ Set.Icc a b, 0 ≤ g t) → f a ≤ f b := by
    intro f g d h
    have mono : MonotoneOn f (Set.Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (fun t ht => (d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => h t (interior_subset ht))
    exact mono (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab
  have lo := compare (J-L) (k-l) (fun t ht => (dj t ht).sub (dl t ht))
    (fun t ht => sub_nonneg.mpr (bounds t ht).1)
  have hi := compare (U-J) (u-k) (fun t ht => (du t ht).sub (dj t ht))
    (fun t ht => sub_nonneg.mpr (bounds t ht).2)
  simp only [Pi.sub_apply] at lo hi
  constructor <;> linarith

/-- For any nonnegative production term, a closed inventory governed
by one effective loss rate cannot fall below its homogeneous solution.
H is the cumulative exposure, and N and N' use a common feed mass. -/
theorem survival_lower_bound {N S k H : ℝ → ℝ} {a b : ℝ}
    (ab : a ≤ b) (start : H a = 0)
    (s : ∀ t ∈ Set.Icc a b, 0 ≤ S t)
    (exposure : ∀ t ∈ Set.Icc a b, HasDerivAt H (k t) t)
    (balance : ∀ t ∈ Set.Icc a b, HasDerivAt N (S t - k t*N t) t) :
    N a * Real.exp (-H b) ≤ N b := by
  have d : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun u => N u * Real.exp (H u)) (S t * Real.exp (H t)) t := by
    intro t ht
    convert (balance t ht).mul (exposure t ht).exp using 1
    ring
  have mono : MonotoneOn (fun u => N u * Real.exp (H u)) (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
    exact fun t ht => mul_nonneg (s t (interior_subset ht)) (Real.exp_pos _).le
  have h := mono (Set.left_mem_Icc.mpr ab) (Set.right_mem_Icc.mpr ab) ab
  simp only [start, Real.exp_zero, mul_one] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h

/-- A homogeneous pool has this solution for differentiable accumulated
exposure, including non-isothermal histories. -/
theorem pool_solution {H : ℝ → ℝ} {t k : ℝ} (initial : ℝ)
    (h : HasDerivAt H k t) :
    HasDerivAt (fun s => initial * Real.exp (-H s))
      (-k * (initial * Real.exp (-H t))) t := by
  convert h.neg.exp.const_mul initial using 1
  simp only [Pi.neg_apply]
  ring

/-- Direct cleavage and radical abstraction both consume one ethane.
This is the balance for the ethane-origin atoms.
An abstracted H atom from the ethane appears in the methane. -/
theorem ethane_inventory {feed ethane cleavage abstraction methyl ethyl donated : ℝ}
    (mass : feed = ethane + cleavage + abstraction)
    (m : methyl = 2*cleavage) (e : ethyl = abstraction) (h : donated = abstraction) :
    2*feed = 2*ethane + methyl + 2*ethyl ∧
    6*feed = 6*ethane + 3*methyl + 5*ethyl + donated := by
  constructor <;> linarith

/-- If K is the light-isotope exposure and the heavy rate multiplier
is α, the instantaneous product ratio relative to the feed is as below. -/
theorem instantaneous_isotope_ratio {light heavy k α K : ℝ}
    (hl : 0 < light) (hh : 0 < heavy) (hk : 0 < k) :
    ((α*k)*(heavy * Real.exp (-(α*K)))) / (k*(light * Real.exp (-K))) /
       (heavy/light) = α * Real.exp ((1-α)*K) := by
  rw [show (1-α)*K = -(α*K) - (-K) by ring, Real.exp_sub]
  field_simp

/-- Fig. 18, 20% light conversion. The printed β-scission factor
rounded to 0.962 cannot give the reported −22‰ instantaneous
composition for a feed at 0‰. -/
theorem rayleigh_methane {α : ℝ} (lo : 0.9615 ≤ α) (hi : α ≤ 0.9625) :
    1000*(α * Real.exp ((1-α)*Real.log (5/4)) - 1) < -28 := by
  have l : Real.log (5/4) ≤ 0.25 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)]
  let x := (1-α)*Real.log (5/4)
  have u : x ≤ 0.009625 := by
    unfold x
    nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ 1-α by linarith)]
  have lower := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at lower
  have p := Real.exp_pos x
  have e : Real.exp x ≤ 1.0098 := by
    have h := (le_inv_comm₀ (show 0 < -x + 1 by linarith) p).mp lower
    rw [inv_eq_one_div, le_div_iff₀ (by linarith : 0 < -x + 1)] at h
    nlinarith
  change 1000*(α * Real.exp x - 1) < -28
  linarith [mul_le_mul_of_nonneg_right hi p.le]

/-- Signed slope for the chapter's linear isotope model on 1/n. -/
theorem isotope_slope {n marked parent : ℝ} (pos : 0 < n) :
    (marked + (n-1)*parent)/n = parent + (marked-parent)*(1/n) := by
  field_simp
  ring

/-- Eq. 29 as printed. A spectator R cannot balance the heavy label. -/
theorem isotope_defect (heavyR : ℕ) : heavyR + 1 ≠ heavyR + 2 := by omega

end GeoLean.Geochemistry.MolecularKinetics.OrganicReactions.Petroleum

namespace GeoLean.Geochemistry.MolecularKinetics.OrganicReactions

alias competing_cracking_channels :=
  GeoLean.Geochemistry.XiaoMolecularChecks.competing_cracking_channels
alias extent_bounds_from_proxy :=
  GeoLean.Geochemistry.XiaoMolecularChecks.extent_bounds_from_proxy

alias thiadiamondoid_table2 :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.thiadiamondoid_table2
alias thiadiamondoid_sulfur_budget :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.thiadiamondoid_sulfur_budget
alias thermal_stage_order :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.thermal_stage_order
alias ethane_g2_reference_gap :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.ethane_g2_reference_gap
alias thiadiamondoid_low_volatility_margin :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.thiadiamondoid_low_volatility_margin
alias thiadiamondoid_unbounded_extent :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.thiadiamondoid_unbounded_extent

end GeoLean.Geochemistry.MolecularKinetics.OrganicReactions
