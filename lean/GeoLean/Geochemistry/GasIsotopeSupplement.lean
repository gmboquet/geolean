import GeoLean.Geochemistry.StableIsotopeFractionation

namespace GeoLean.Geochemistry.GasIsotopeSupplement

open GeoLean.Geochemistry.StableIsotopeFractionation
open Set

/-- Thiagarajan et al. SI Appendix p. 3, epsilon in per mille from two delta
values on one positive standard. Numerator species is the first subscript. -/
noncomputable def eps (a b : ℝ) : ℝ := 1000 * ((1000 + a) / (1000 + b) - 1)

theorem eps_from_measurements {ra rb standard : ℝ} (hb : 0 < rb) (hs : 0 < standard) :
    1000 * (ra / rb - 1) = eps (delta ra standard) (delta rb standard) := by
  unfold eps
  rw [fractionation_from_delta hb hs]

/-- Dataset S2 p. 1, first Haynesville row, normalized by its own methane or
ethane value. These two results can be compared on one sampled gas. -/
theorem haynesville_observed_epsilon {methane ethane propane standard : ℝ}
    (mp : 0 < methane) (ep : 0 < ethane) (sp : 0 < standard)
    (c1 : delta methane standard = -38.78) (c2 : delta ethane standard = -19.88)
    (c3 : delta propane standard = -15.54) :
    1000 * (ethane / methane - 1) = 945000 / 48061 ∧
    1000 * (propane / ethane - 1) = 108500 / 24503 := by
  rw [eps_from_measurements mp sp, eps_from_measurements ep sp, c1, c2, c3]
  norm_num [eps]

/-- Dataset S1 p. 1, all Haynesville methane apparent temperatures and their
one-SE errors, Celsius. The hull avoids linking rows by field name or row order. -/
theorem haynesville_temperature_hull {temperature center se : ℝ}
    (sourceRow : (center, se) ∈ ([(198,15), (185,15), (169,13), (189,14), (207,15)] :
      List (ℝ × ℝ))) (error : |temperature - center| ≤ se) :
    temperature ∈ Icc 156 222 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at sourceRow
  obtain ⟨lo, hi⟩ := abs_le.mp error
  rcases sourceRow with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> constructor <;> linarith

/-- If both methane measurements target the same underlying δ¹³C within
their stated error scales, the first S2 Haynesville row admits exactly one S1
candidate among the five produced gases. This is a conditional data linkage. -/
theorem haynesville_carbon_match {common c1temp c1delta c1se : ℝ}
    (row : (c1delta, c1temp, c1se) ∈
      ([(-38.91,198,15), (-35.24,185,15), (-35.96,169,13), (-35.43,189,14),
        (-35.40,207,15)] : List (ℝ × ℝ × ℝ)))
    (s1 : |common - c1delta| ≤ 0.5) (s2 : |common - (-38.78)| ≤ 0.5) :
    c1temp = 198 ∧ c1se = 15 := by
  obtain ⟨a,b⟩ := abs_le.mp s1
  obtain ⟨c,d⟩ := abs_le.mp s2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
  rcases row with h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  · exact ⟨rfl,rfl⟩
  all_goals exfalso; linarith

/-- Dataset S3 pp. 4–5, integer temperature rows 156 through 222 inclusive.
Columns are carbon epsilon C2−C1 and C3−C2 in tenths of a per mille. -/
def carbonTenths : List (ℕ × ℕ) :=
  [(73, 26), (72, 26), (72, 25), (71, 25), (71, 25), (71, 25), (70, 25),
   (70, 25), (69, 24), (69, 24), (69, 24), (68, 24), (68, 24), (67, 24),
   (67, 24), (67, 24), (66, 23), (66, 23), (66, 23), (65, 23), (65, 23),
   (64, 23), (64, 23), (64, 22), (63, 22), (63, 22), (63, 22), (62, 22),
   (62, 22), (62, 22), (61, 22), (61, 21), (61, 21), (60, 21), (60, 21),
   (60, 21), (59, 21), (59, 21), (59, 21), (58, 20), (58, 20), (58, 20),
   (57, 20), (57, 20), (57, 20), (56, 20), (56, 20), (56, 20), (55, 19),
   (55, 19), (55, 19), (55, 19), (54, 19), (54, 19), (54, 19), (53, 19),
   (53, 19), (53, 19), (53, 18), (52, 18), (52, 18), (52, 18), (51, 18),
   (51, 18), (51, 18), (51, 18), (50, 18)]

theorem equilibrium_table_range :
    carbonTenths.length = 67 ∧
      ∀ p ∈ carbonTenths, 50 ≤ p.1 ∧ p.1 ≤ 73 ∧ 18 ≤ p.2 ∧ p.2 ≤ 26 := by
  decide

/-- Use the authors' measurement and DFT errors as separate rectangular
sensitivity bounds (SI Appendix p. 3). Allow 0.05 for rounding S3 epsilon.
For the S2 first Haynesville gas, methane versus ethane remains separated
at every tabulated temperature within the S1 one-SE temperature hull. -/
theorem haynesville_ethane_methane_separation
    {methane ethane standard model : ℝ} {p : ℕ × ℕ}
    (mp : 0 < methane) (sp : 0 < standard)
    (c1 : |delta methane standard - (-38.78)| ≤ 0.5)
    (c2 : |delta ethane standard - (-19.88)| ≤ 0.5)
    (row : p ∈ carbonTenths)
    (modelError : |model - p.1 / (10 : ℝ)| ≤ 2.05) :
    model + 9 < 1000 * (ethane / methane - 1) := by
  obtain ⟨c1lo, c1hi⟩ := abs_le.mp c1
  have c2lo := (abs_le.mp c2).1
  have tab : (p.1 : ℝ) ≤ 73 := by exact_mod_cast (equilibrium_table_range.2 p row).2.1
  have modelHi := (abs_le.mp modelError).2
  have denom : 0 < 1000 + delta methane standard := by linarith
  have ratio : 1.0186 < (1000 + delta ethane standard) / (1000 + delta methane standard) := by
    apply (lt_div_iff₀ denom).2
    linarith
  rw [eps_from_measurements mp sp]
  unfold eps
  linarith

/-- The same sample can agree with the C3−C2 range. The witness moves
ethane and propane deltas by +0.5 and −0.5 respectively, and stays within
the representative ±2 per mille DFT interval of every checked S3 grid row. -/
theorem haynesville_propane_ethane_overlap {p : ℕ × ℕ} (row : p ∈ carbonTenths) :
    ∃ e c : ℝ, |e - (-19.88)| ≤ 0.5 ∧ |c - (-15.54)| ≤ 0.5 ∧
      |eps c e - p.2 / (10 : ℝ)| ≤ 2 := by
  have lo : 18 ≤ (p.2 : ℝ) := by exact_mod_cast (equilibrium_table_range.2 p row).2.2.1
  have hi : (p.2 : ℝ) ≤ 26 := by exact_mod_cast (equilibrium_table_range.2 p row).2.2.2
  refine ⟨-19.38, -16.04, by norm_num, by norm_num, ?_⟩
  rw [abs_le]
  norm_num [eps]
  constructor <;> linarith

/-- Convert Turner's 1000 log(alpha) in the later independent fits to the
epsilon convention used in Dataset S3. -/
noncomputable def logToEps (x : ℝ) : ℝ := 1000 * (Real.exp (x / 1000) - 1)

theorem logToEps_correct {alpha : ℝ} (h : 0 < alpha) :
    logToEps (1000 * Real.log alpha) = 1000 * (alpha - 1) := by
  simp [logToEps, Real.exp_log h]

/-- At the matching 150 °C row, S3 prints 4.7 (D C3−C2) and 40.5
(D C2−C1). Allowing table rounding of 0.05, the later nominal fits yield
opposite sign for the first and a separation above 9 per mille for the second.
These offsets alone are smaller than the representative ±30 DFT uncertainty. -/
theorem later_fits_vs_dataset3 {old32 old21 : ℝ}
    (s32 : |old32 - 4.7| ≤ 0.05) (s21 : |old21 - 40.5| ≤ 0.05) :
    logToEps (propaneEthaneFit 423.15) < 0 ∧ 0 < old32 ∧
      old21 + 9 < logToEps (ethaneMethaneFit 423.15) := by
  obtain ⟨_, h32, h21, _⟩ := later_hydrogen_fits_at_150_C
  have negExp := Real.exp_lt_one_iff.mpr (show propaneEthaneFit 423.15 / 1000 < 0 by linarith)
  have lowExp := Real.add_one_le_exp (ethaneMethaneFit 423.15 / 1000)
  unfold logToEps
  constructor
  · linarith
  constructor
  · linarith [(abs_le.mp s32).1]
  · linarith [(abs_le.mp s21).2]

#print axioms eps_from_measurements
#print axioms haynesville_observed_epsilon
#print axioms haynesville_carbon_match
#print axioms haynesville_temperature_hull
#print axioms equilibrium_table_range
#print axioms haynesville_ethane_methane_separation
#print axioms haynesville_propane_ethane_overlap
#print axioms logToEps_correct
#print axioms later_fits_vs_dataset3

end GeoLean.Geochemistry.GasIsotopeSupplement

namespace GeoLean.Geochemistry.GasIsotopeSupplement

open Set

/-- Eliminate one uncertain numerator. All isotope amounts here are the
positive, dimensionless 1000 + δ values in the SI fractionation definition. -/
theorem numerator_window {e a b l h : ℝ}
    (ep : 0 < e) (ordered : a ≤ b) (lp : 0 < l) (bounds : l ≤ h) :
    (∃ x ∈ Icc a b, x / e ∈ Icc l h) ↔ e ∈ Icc (a/h) (b/l) := by
  have hp := lp.trans_le bounds
  simp only [mem_Icc, le_div_iff₀ ep, div_le_iff₀ ep, div_le_iff₀ hp, le_div_iff₀ lp]
  constructor
  · rintro ⟨x, ⟨xa,xb⟩, xl,xh⟩
    constructor <;> linarith
  · rintro ⟨eh,el⟩
    exact ⟨max a (l*e), ⟨le_max_left _ _, max_le ordered (by linarith)⟩,
      le_max_right _ _, max_le (by linarith) (mul_le_mul_of_nonneg_right bounds ep.le)⟩

/-- Eliminate the methane denominator when testing ethane/methane.
Reversal swaps the endpoints and changes division into multiplication. -/
theorem denominator_window {e a b l h : ℝ}
    (ep : 0 < e) (ap : 0 < a) (ordered : a ≤ b) (lp : 0 < l) (bounds : l ≤ h) :
    (∃ x ∈ Icc a b, e / x ∈ Icc l h) ↔ e ∈ Icc (a*l) (b*h) := by
  have hp := lp.trans_le bounds
  constructor
  · rintro ⟨x, ⟨xa,xb⟩, xl,xh⟩
    have xp := ap.trans_le xa
    exact ⟨by linarith [(le_div_iff₀ xp).mp xl, mul_le_mul_of_nonneg_left xa lp.le],
      by linarith [(div_le_iff₀ xp).mp xh, mul_le_mul_of_nonneg_left xb hp.le]⟩
  · rintro ⟨el,eh⟩
    have m : 0 < max a (e/h) := ap.trans_le (le_max_left _ _)
    have upper : max a (e/h) ≤ e/l :=
      max_le ((le_div_iff₀ lp).mpr el) (div_le_div_of_nonneg_left ep.le lp bounds)
    refine ⟨max a (e/h), ⟨le_max_left _ _, max_le ordered ((div_le_iff₀ hp).mpr eh)⟩,
      (le_div_iff₀ m).mpr ?_, (div_le_iff₀ m).mpr ?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ lp).mp upper
    · rw [mul_comm]
      exact (div_le_iff₀ hp).mp (le_max_right _ _)

/-- The same ethane measurement must work for both isotope contrasts.
Applied to the methane or butane window and the propane window, this is
the exact finite-temperature interval test used on the S2 measurements. -/
theorem common_ethane_test {a b c d g h : ℝ} {P Q : ℝ → Prop}
    (positive : 0 < a)
    (first : ∀ e, 0 < e → (P e ↔ e ∈ Icc c d))
    (second : ∀ e, 0 < e → (Q e ↔ e ∈ Icc g h)) :
    (∃ e ∈ Icc a b, P e ∧ Q e) ↔ max a (max c g) ≤ min b (min d h) := by
  constructor
  · rintro ⟨e, ⟨ea,eb⟩, p,q⟩
    obtain ⟨ec,ed⟩ := (first e (positive.trans_le ea)).mp p
    obtain ⟨eg,eh⟩ := (second e (positive.trans_le ea)).mp q
    exact (max_le ea (max_le ec eg)).trans (le_min eb (le_min ed eh))
  · intro ok
    let e := max a (max c g)
    have lo : a ≤ e := le_max_left _ _
    have hi : e ≤ min b (min d h) := ok
    have mid : max c g ≤ e := le_max_right _ _
    have both : e ≤ min d h := hi.trans (min_le_right _ _)
    exact ⟨e, ⟨lo, hi.trans (min_le_left _ _)⟩, (first e (positive.trans_le lo)).mpr
      ⟨(le_max_left _ _).trans mid, both.trans (min_le_left _ _)⟩,
      (second e (positive.trans_le lo)).mpr
      ⟨(le_max_right _ _).trans mid, both.trans (min_le_right _ _)⟩⟩

/-- Compare S3 and S4 with a reversed experimental fractionation. The
ratio between model and experiment is the product of two positive factors.
Use 1 - 1/z ≤ log z ≤ z - 1 rather than evaluating floating-point logs. -/
private theorem log_contrast {eq kin rev : ℝ}
    (ep : 0 < eq) (kp : 0 < kin) (rp : 0 < rev)
    (lo : 0.997 ≤ eq * rev) (hi : eq * rev ≤ 1.002)
    (contrast : 1.046 ≤ kin * rev) :
    |1000 * Real.log eq + 1000 * Real.log rev| < 3.1 ∧
      43 < 1000 * Real.log kin + 1000 * Real.log rev := by
  rw [← mul_add, ← mul_add, ← Real.log_mul ep.ne' rp.ne', ← Real.log_mul kp.ne' rp.ne']
  have floor (z : ℝ) (zp : 0 < z) : 1 - 1/z ≤ Real.log z := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr zp)
    rw [Real.log_inv] at h
    rw [one_div]
    linarith
  have leq : 1/(eq*rev) < 1.0031 := (div_lt_iff₀ (mul_pos ep rp)).mpr (by linarith)
  have lkin : 1/(kin*rev) < 0.957 := (div_lt_iff₀ (mul_pos kp rp)).mpr (by linarith)
  exact ⟨abs_lt.mpr ⟨by linarith [floor _ (mul_pos ep rp)],
    by linarith [Real.log_le_sub_one_of_pos (mul_pos ep rp)]⟩,
    by linarith [floor _ (mul_pos kp rp)]⟩

/-- Xie (2024) as reported by Turner (2025) §4.1. C3/C2 and C3/C1 hydrogen,
200 °C. Each tabulated epsilon, including the reversed experimental one,
may vary by 0.05 per mille. The bounds concern the reported central values
and decimal precision. Laboratory and electronic errors are separate. -/
theorem hydrogen_at_200C {eq kin rev : ℝ}
    (row : (eq ∈ Icc 1.00295 1.00305 ∧ kin ∈ Icc 1.05245 1.05255 ∧
              rev ∈ Icc 0.99435 0.99445) ∨
           (eq ∈ Icc 1.03365 1.03375 ∧ kin ∈ Icc 1.18875 1.18885 ∧
              rev ∈ Icc 0.96815 0.96825)) :
    |1000 * Real.log eq + 1000 * Real.log rev| < 3.1 ∧
      43 < 1000 * Real.log kin + 1000 * Real.log rev := by
  rcases row with ⟨⟨e,f⟩,⟨k,_⟩,⟨r,s⟩⟩ | ⟨⟨e,f⟩,⟨k,_⟩,⟨r,s⟩⟩
  all_goals
    apply log_contrast (by linarith) (by linarith) (by linarith)
    · linarith [mul_le_mul e r (by norm_num) (by linarith)]
    · linarith [mul_le_mul f s (by linarith) (by norm_num)]
    · linarith [mul_le_mul k r (by norm_num) (by linarith)]

#print axioms numerator_window
#print axioms denominator_window
#print axioms common_ethane_test
#print axioms hydrogen_at_200C

end GeoLean.Geochemistry.GasIsotopeSupplement

namespace GeoLean.Geochemistry.GasIsotopeSupplement

/-- The SI Appendix's printed radical equations 41 and 60 have hydrogen
defects +1 and −2 per forward extent. With zero aggregate defect from the
other 77 reactions, the closed inventory is constant only under a specific
relation between these two extents. Signed extents allow reverse reactions. -/
theorem radical_hydrogen_balance (initial final extent41 extent60 other : ℝ)
    (remaining : other = 0)
    (ledger : final = initial + ((4 + 1) - 4) * extent41 +
        ((6 + 1) - 9) * extent60 + other) :
    final = initial ↔ extent41 = 2 * extent60 := by
  constructor <;> intro h <;> linarith

/-- Dataset S3. The checked lower bound for the CO₂/methane carbon
fractionation exceeds the product of the two corresponding upper bounds
via ethane. Even a different perturbation for each ratio cannot reconcile
these three claims with one set of positive isotope ratios. -/
theorem incompatible_carbon_cycle {carbon methane ethane lower upper₁ upper₂ : ℝ}
    (hc : 0 < carbon) (hm : 0 < methane) (he : 0 < ethane)
    (direct : lower ≤ carbon / methane)
    (first : carbon / ethane ≤ upper₁) (second : ethane / methane ≤ upper₂)
    (gap : 0.5048425 ≤ 1000 * (lower - upper₁ * upper₂)) : False := by
  have order := mul_le_mul first second (div_pos he hm).le ((div_pos hc he).le.trans first)
  rw [show carbon / ethane * (ethane / methane) = carbon / methane by
    field_simp] at order
  linarith

end GeoLean.Geochemistry.GasIsotopeSupplement
