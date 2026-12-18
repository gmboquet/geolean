import Mathlib.Tactic

/-!
# Inventory reconstruction at zero depth

A nonnegative fixed offset removes available inventory before a conservative
face calculation. If transported material is bounded by a speed cap times the
inventory, the reconstructed material and reconstructed kinetic terms are
Lipschitz in conserved variables, including a state with zero inventory.
The concentration quotient itself is not assumed continuous at zero inventory.
-/

namespace GeoLean.Numerics.InventoryReconstruction

/-- Inventory remaining after subtracting a fixed offset. -/
noncomputable def reconstructedDepth (offset depth : ℝ) : ℝ := max (depth - offset) 0

/-- Concentration of transported material with the dry convention. -/
noncomputable def concentration (depth amount : ℝ) : ℝ :=
  if 0 < depth then amount / depth else 0

/-- Nonnegative fraction of the inventory retained at the face. -/
noncomputable def donorFraction (offset depth : ℝ) : ℝ :=
  concentration depth (reconstructedDepth offset depth)

/-- Transported material retained in the reconstructed inventory. -/
noncomputable def reconstructedMomentum (offset depth amount : ℝ) : ℝ :=
  donorFraction offset depth * amount

/-- Momentum carried by another component of the same donor's velocity. -/
noncomputable def reconstructedKinetic (offset depth first second : ℝ) : ℝ :=
  reconstructedMomentum offset depth first * concentration depth second

private theorem reconstructedDepth_nonneg (offset depth : ℝ) :
    0 ≤ reconstructedDepth offset depth := le_max_right _ _

private theorem reconstructedDepth_le_depth {offset depth : ℝ}
    (hoffset : 0 ≤ offset) (hdepth : 0 ≤ depth) :
    reconstructedDepth offset depth ≤ depth :=
  max_le (sub_le_self _ hoffset) hdepth

private theorem reconstructedDepth_increment {offset h k : ℝ} (horder : k ≤ h) :
    0 ≤ reconstructedDepth offset h - reconstructedDepth offset k ∧
      reconstructedDepth offset h - reconstructedDepth offset k ≤ h - k := by
  constructor
  · exact sub_nonneg.mpr (max_le_max (sub_le_sub_right horder _) le_rfl)
  · unfold reconstructedDepth
    have hceil : max (h - offset) 0 ≤ h - k + max (k - offset) 0 := by
      apply max_le
      · have hl := le_max_left (k - offset) (0 : ℝ)
        linarith only [hl]
      · have hr := le_max_right (k - offset) (0 : ℝ)
        linarith only [horder, hr]
    linarith only [hceil]

/-- Subtracting and clipping a fixed offset is nonexpansive in the inventory. -/
theorem reconstructedDepth_abs_sub_le (offset h k : ℝ) :
    |reconstructedDepth offset h - reconstructedDepth offset k| ≤ |h - k| := by
  rcases le_total k h with horder | horder
  · have bound := reconstructedDepth_increment (offset := offset) horder
    simpa only [abs_of_nonneg bound.1, abs_of_nonneg (sub_nonneg.mpr horder)] using bound.2
  · rw [abs_sub_comm (reconstructedDepth offset h), abs_sub_comm h]
    have bound := reconstructedDepth_increment (offset := offset) horder
    simpa only [abs_of_nonneg bound.1, abs_of_nonneg (sub_nonneg.mpr horder)] using bound.2

private theorem mul_concentration_eq {depth amount cap : ℝ}
    (hdepth : 0 ≤ depth) (hcone : |amount| ≤ cap * depth) :
    depth * concentration depth amount = amount := by
  by_cases hwet : 0 < depth
  · rw [concentration, if_pos hwet, mul_div_cancel₀ _ hwet.ne']
  · have hdry := le_antisymm (le_of_not_gt hwet) hdepth
    have haz : |amount| ≤ 0 := by simpa only [hdry, mul_zero] using hcone
    have hzero := abs_eq_zero.mp (le_antisymm haz (abs_nonneg amount))
    simp only [hdry, zero_mul, hzero]

private theorem concentration_abs_le {depth amount cap : ℝ}
    (hcap : 0 ≤ cap) (hcone : |amount| ≤ cap * depth) :
    |concentration depth amount| ≤ cap := by
  by_cases hwet : 0 < depth
  · rw [concentration, if_pos hwet, abs_div, abs_of_pos hwet]
    exact (div_le_iff₀ hwet).2 hcone
  · simpa only [concentration, if_neg hwet, abs_zero] using hcap

private theorem donorFraction_mem {offset depth : ℝ}
    (hoffset : 0 ≤ offset) (hdepth : 0 ≤ depth) :
    0 ≤ donorFraction offset depth ∧ donorFraction offset depth ≤ 1 := by
  by_cases hwet : 0 < depth
  · rw [donorFraction, concentration, if_pos hwet]
    exact ⟨div_nonneg (reconstructedDepth_nonneg _ _) hdepth,
      (div_le_iff₀ hwet).2 (by simpa only [one_mul] using reconstructedDepth_le_depth hoffset hdepth)⟩
  · simp [donorFraction, concentration, hwet]

/-- At positive opening inventory the retained ratio is the clipped
inventory divided by the original inventory. -/
theorem donorFraction_of_wet {offset depth : ℝ} (wet : 0 < depth) :
    donorFraction offset depth = max (depth - offset) 0 / depth := by
  rw [donorFraction, concentration, if_pos wet, reconstructedDepth]

theorem donorFraction_at_dry (offset : ℝ) : donorFraction offset 0 = 0 := by
  simp [donorFraction, concentration]

/-- No transported load is assigned to the zero-inventory state. -/
theorem reconstructedMomentum_at_dry (offset amount : ℝ) :
    reconstructedMomentum offset 0 amount = 0 := by
  rw [reconstructedMomentum, donorFraction_at_dry, zero_mul]

/-- A nonnegative removal produces a nondecreasing retained ratio as
opening inventory increases, including across the clipping threshold. -/
theorem donorFraction_monotone {offset : ℝ} (offsetNonnegative : 0 ≤ offset) :
    Monotone (donorFraction offset) := by
  intro low high ordered
  by_cases lowWet : 0 < low
  · have highWet := lowWet.trans_le ordered
    rw [donorFraction_of_wet lowWet, donorFraction_of_wet highWet]
    by_cases below : low ≤ offset
    · rw [max_eq_right (sub_nonpos.mpr below), zero_div]
      exact div_nonneg (le_max_right _ _) highWet.le
    · have above : offset ≤ low := (lt_of_not_ge below).le
      rw [max_eq_left (sub_nonneg.mpr above), max_eq_left (sub_nonneg.mpr (above.trans ordered))]
      apply (div_le_div_iff₀ lowWet highWet).2
      have removed := mul_le_mul_of_nonneg_left ordered offsetNonnegative
      nlinarith only [removed]
  · have ratioLow : donorFraction offset low = 0 := by simp [donorFraction, concentration, lowWet]
    rw [ratioLow]
    by_cases highWet : 0 < high
    · rw [donorFraction_of_wet highWet]
      exact div_nonneg (le_max_right _ _) highWet.le
    · simp [donorFraction, concentration, highWet]

/-- The endpoints of an opening-inventory interval enclose every
admissible retained ratio on that interval. -/
theorem donorFraction_depth_interval {offset low depth high : ℝ}
    (offsetNonnegative : 0 ≤ offset) (inLower : low ≤ depth) (inUpper : depth ≤ high) :
    donorFraction offset low ≤ donorFraction offset depth ∧
      donorFraction offset depth ≤ donorFraction offset high :=
  ⟨donorFraction_monotone offsetNonnegative inLower, donorFraction_monotone offsetNonnegative inUpper⟩

/-- Signed load endpoints may reverse which ratio endpoint gives the extremum.
The interval is valid for any subset of this input box, including a dry-load
constraint that couples load and inventory. -/
theorem reconstructedMomentum_box_bounds {offset low depth high loadLow amount loadHigh : ℝ}
    (offsetNonnegative : 0 ≤ offset) (depthNonnegative : 0 ≤ depth)
    (inLower : low ≤ depth) (inUpper : depth ≤ high) (amountLower : loadLow ≤ amount)
    (amountUpper : amount ≤ loadHigh) :
    min (donorFraction offset low * loadLow) (donorFraction offset high * loadLow) ≤
        reconstructedMomentum offset depth amount ∧
      reconstructedMomentum offset depth amount ≤
        max (donorFraction offset low * loadHigh) (donorFraction offset high * loadHigh) := by
  have range := donorFraction_depth_interval offsetNonnegative inLower inUpper
  have ratioNonnegative := (donorFraction_mem offsetNonnegative depthNonnegative).1
  unfold reconstructedMomentum
  constructor
  · calc
      _ ≤ donorFraction offset depth * loadLow := by
        by_cases nonnegative : 0 ≤ loadLow
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right range.1 nonnegative)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right range.2 (le_of_not_ge nonnegative))
      _ ≤ _ := mul_le_mul_of_nonneg_left amountLower ratioNonnegative
  · calc
      _ ≤ donorFraction offset depth * loadHigh :=
        mul_le_mul_of_nonneg_left amountUpper ratioNonnegative
      _ ≤ _ := by
        by_cases nonnegative : 0 ≤ loadHigh
        · exact (mul_le_mul_of_nonneg_right range.2 nonnegative).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_right range.1 (le_of_not_ge nonnegative)).trans (le_max_left _ _)

theorem donorFraction_zero_offset_of_wet {depth : ℝ} (wet : 0 < depth) :
    donorFraction 0 depth = 1 := by
  rw [donorFraction_of_wet wet, sub_zero, max_eq_left wet.le, div_self wet.ne']

/-- Removing zero inventory preserves an admissible load. Exact vacuum
uses its zero-load convention instead of requiring the fraction to equal one. -/
theorem reconstructedMomentum_zero_offset {depth amount : ℝ}
    (depthNonnegative : 0 ≤ depth) (dryLoad : depth = 0 → amount = 0) :
    reconstructedMomentum 0 depth amount = amount := by
  by_cases wet : 0 < depth
  · rw [reconstructedMomentum, donorFraction_zero_offset_of_wet wet, one_mul]
  · have dry := le_antisymm (le_of_not_gt wet) depthNonnegative
    rw [dry, reconstructedMomentum_at_dry, dryLoad dry]

private theorem mul_donorFraction_eq {offset depth : ℝ}
    (hoffset : 0 ≤ offset) (hdepth : 0 ≤ depth) :
    depth * donorFraction offset depth = reconstructedDepth offset depth := by
  apply mul_concentration_eq (cap := 1) hdepth
  rw [abs_of_nonneg (reconstructedDepth_nonneg _ _), one_mul]
  exact reconstructedDepth_le_depth hoffset hdepth

/-- The donor fraction is Lipschitz after multiplication by the smaller
opening inventory. The result also applies when the smaller state is dry. -/
theorem weighted_donorFraction_abs_sub_le {offset h k : ℝ}
    (hoffset : 0 ≤ offset) (hk : 0 ≤ k) (horder : k ≤ h) :
    k * |donorFraction offset h - donorFraction offset k| ≤ h - k := by
  have hh := hk.trans horder
  have hfrac := donorFraction_mem hoffset hh
  have hInc := reconstructedDepth_increment (offset := offset) horder
  have hspan : 0 ≤ h - k := sub_nonneg.mpr horder
  have high : (h - k) * donorFraction offset h ≤ h - k := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac.2 hspan
  have low := mul_nonneg hspan hfrac.1
  calc
    _ = |k * (donorFraction offset h - donorFraction offset k)| := by
      rw [abs_mul, abs_of_nonneg hk]
    _ = |(reconstructedDepth offset h - reconstructedDepth offset k)
          - (h - k) * donorFraction offset h| := by
      have identity : k * (donorFraction offset h - donorFraction offset k) =
          (h * donorFraction offset h - k * donorFraction offset k)
            - (h - k) * donorFraction offset h := by ring
      rw [identity, mul_donorFraction_eq hoffset hh, mul_donorFraction_eq hoffset hk]
    _ ≤ h - k := abs_le.mpr ⟨by linarith only [hInc.1, high], by linarith only [hInc.2, low]⟩

private theorem reconstructedMomentum_abs_le {offset depth amount cap : ℝ}
    (hoffset : 0 ≤ offset) (hdepth : 0 ≤ depth) (hcone : |amount| ≤ cap * depth) :
    |reconstructedMomentum offset depth amount| ≤ cap * depth := by
  have hfrac := donorFraction_mem hoffset hdepth
  rw [reconstructedMomentum, abs_mul, abs_of_nonneg hfrac.1]
  have hscaled : donorFraction offset depth * |amount| ≤ |amount| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfrac.2 (abs_nonneg amount)
  exact hscaled.trans hcone

private theorem reconstructedMomentum_abs_sub_le_of_le {offset h k a b cap : ℝ}
    (hoffset : 0 ≤ offset) (hk : 0 ≤ k) (horder : k ≤ h)
    (hcap : 0 ≤ cap) (hb : |b| ≤ cap * k) :
    |reconstructedMomentum offset h a - reconstructedMomentum offset k b| ≤
      |a - b| + cap * (h - k) := by
  have hfrac := donorFraction_mem hoffset (hk.trans horder)
  have weighted := weighted_donorFraction_abs_sub_le hoffset hk horder
  have hfirst : |donorFraction offset h * (a - b)| ≤ |a - b| := by
    rw [abs_mul, abs_of_nonneg hfrac.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfrac.2 (abs_nonneg (a - b))
  have hsecond : |(donorFraction offset h - donorFraction offset k) * b| ≤ cap * (h - k) := by
    rw [abs_mul]
    calc
      _ ≤ |donorFraction offset h - donorFraction offset k| * (cap * k) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = cap * (k * |donorFraction offset h - donorFraction offset k|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left weighted hcap
  calc
    _ = |donorFraction offset h * (a - b) + (donorFraction offset h - donorFraction offset k) * b| := by
      congr 1
      unfold reconstructedMomentum
      ring
    _ ≤ |donorFraction offset h * (a - b)| + |(donorFraction offset h - donorFraction offset k) * b| :=
      abs_add_le _ _
    _ ≤ _ := add_le_add hfirst hsecond

/-- Reconstructed momentum is Lipschitz on the nonnegative inventory cone. -/
theorem reconstructedMomentum_abs_sub_le {offset h k a b cap : ℝ}
    (hoffset : 0 ≤ offset) (hh : 0 ≤ h) (hk : 0 ≤ k) (hcap : 0 ≤ cap)
    (ha : |a| ≤ cap * h) (hb : |b| ≤ cap * k) :
    |reconstructedMomentum offset h a - reconstructedMomentum offset k b| ≤
      |a - b| + cap * |h - k| := by
  rcases le_total k h with horder | horder
  · rw [abs_of_nonneg (sub_nonneg.mpr horder)]
    exact reconstructedMomentum_abs_sub_le_of_le hoffset hk horder hcap hb
  · rw [abs_sub_comm (reconstructedMomentum offset h a), abs_sub_comm a,
      abs_sub_comm h, abs_of_nonneg (sub_nonneg.mpr horder)]
    exact reconstructedMomentum_abs_sub_le_of_le hoffset hh horder hcap ha

/-- The concentration difference times the smaller inventory can be bounded
without any positive lower bound on either depth. -/
theorem weighted_concentration_abs_sub_le {h k a b cap : ℝ}
    (hk : 0 ≤ k) (horder : k ≤ h) (hcap : 0 ≤ cap)
    (ha : |a| ≤ cap * h) (hb : |b| ≤ cap * k) :
    k * |concentration h a - concentration k b| ≤ |a - b| + (h - k) * cap := by
  have hspan : 0 ≤ h - k := sub_nonneg.mpr horder
  have hvelocity := concentration_abs_le hcap ha
  calc
    _ = |k * (concentration h a - concentration k b)| := by rw [abs_mul, abs_of_nonneg hk]
    _ = |(a - b) - (h - k) * concentration h a| := by
      have identity : k * (concentration h a - concentration k b) =
          (h * concentration h a - k * concentration k b) - (h - k) * concentration h a := by ring
      rw [identity, mul_concentration_eq (hk.trans horder) ha, mul_concentration_eq hk hb]
    _ ≤ |a - b| + |(h - k) * concentration h a| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hspan]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hvelocity hspan) _

private theorem reconstructedKinetic_abs_sub_le_of_le {offset h k a b c d capFirst capSecond : ℝ}
    (hoffset : 0 ≤ offset) (hk : 0 ≤ k) (horder : k ≤ h)
    (hfirst : 0 ≤ capFirst) (hsecond : 0 ≤ capSecond)
    (hb : |b| ≤ capFirst * k) (hc : |c| ≤ capSecond * h) (hd : |d| ≤ capSecond * k) :
    |reconstructedKinetic offset h a c - reconstructedKinetic offset k b d| ≤
      capSecond * |a - b| + capFirst * |c - d| + 2 * capFirst * capSecond * (h - k) := by
  let rmh := reconstructedMomentum offset h a
  let rmk := reconstructedMomentum offset k b
  let ch := concentration h c
  let ck := concentration k d
  have hm := reconstructedMomentum_abs_sub_le_of_le (a := a) hoffset hk horder hfirst hb
  have hmk := reconstructedMomentum_abs_le hoffset hk hb
  have hv := concentration_abs_le hsecond hc
  have hvChange := weighted_concentration_abs_sub_le hk horder hsecond hc hd
  have firstTerm : |(rmh - rmk) * ch| ≤ (|a - b| + capFirst * (h - k)) * capSecond := by
    rw [abs_mul]
    have hprod := mul_le_mul_of_nonneg_right hm (abs_nonneg ch)
    exact hprod.trans (mul_le_mul_of_nonneg_left hv
      (add_nonneg (abs_nonneg _) (mul_nonneg hfirst (sub_nonneg.mpr horder))))
  have secondTerm : |rmk * (ch - ck)| ≤ capFirst * (|c - d| + (h - k) * capSecond) := by
    rw [abs_mul]
    calc
      _ ≤ (capFirst * k) * |ch - ck| := mul_le_mul_of_nonneg_right hmk (abs_nonneg _)
      _ = capFirst * (k * |ch - ck|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvChange hfirst
  calc
    _ = |(rmh - rmk) * ch + rmk * (ch - ck)| := by
      change |rmh * ch - rmk * ck| = _
      congr 1
      ring
    _ ≤ |(rmh - rmk) * ch| + |rmk * (ch - ck)| := abs_add_le _ _
    _ ≤ _ := add_le_add firstTerm secondTerm
    _ = _ := by ring

/-- A reconstructed kinetic flux is Lipschitz in depth and both momentum
components. The caps can differ by direction. No inverse depth bound appears. -/
theorem reconstructedKinetic_abs_sub_le {offset h k a b c d capFirst capSecond : ℝ}
    (hoffset : 0 ≤ offset) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hfirst : 0 ≤ capFirst) (hsecond : 0 ≤ capSecond)
    (ha : |a| ≤ capFirst * h) (hb : |b| ≤ capFirst * k)
    (hc : |c| ≤ capSecond * h) (hd : |d| ≤ capSecond * k) :
    |reconstructedKinetic offset h a c - reconstructedKinetic offset k b d| ≤
      capSecond * |a - b| + capFirst * |c - d| + 2 * capFirst * capSecond * |h - k| := by
  rcases le_total k h with horder | horder
  · rw [abs_of_nonneg (sub_nonneg.mpr horder)]
    exact reconstructedKinetic_abs_sub_le_of_le hoffset hk horder hfirst hsecond hb hc hd
  · rw [abs_sub_comm (reconstructedKinetic offset h a c), abs_sub_comm a, abs_sub_comm c,
      abs_sub_comm h, abs_of_nonneg (sub_nonneg.mpr horder)]
    exact reconstructedKinetic_abs_sub_le_of_le hoffset hh horder hfirst hsecond ha hd hc

/-- Both reconstructed terms vanish exactly at zero inventory. -/
theorem dry_reconstructed_terms (offset a b : ℝ) :
    reconstructedMomentum offset 0 a = 0 ∧ reconstructedKinetic offset 0 a b = 0 := by
  simp [reconstructedMomentum, reconstructedKinetic, donorFraction, concentration]

/-- Clip a transported amount to the speed cone at nonnegative inventory. -/
noncomputable def clipMomentum (cap depth amount : ℝ) : ℝ :=
  min (cap * max depth 0) (max (-(cap * max depth 0)) amount)

/-- Componentwise clipping maps every state into the prescribed cone. -/
theorem clipMomentum_abs_le (depth amount : ℝ) {cap : ℝ} (hcap : 0 ≤ cap) :
    |clipMomentum cap depth amount| ≤ cap * max depth 0 := by
  have radius := mul_nonneg hcap (le_max_right depth (0 : ℝ))
  unfold clipMomentum
  apply abs_le.mpr
  constructor
  · apply le_min
    · exact (neg_nonpos.mpr radius).trans radius
    · exact le_max_left _ _
  · exact min_le_left _ _

/-- The projection leaves already admissible components unchanged. -/
theorem clipMomentum_eq {cap depth amount : ℝ}
    (hdepth : 0 ≤ depth) (hcone : |amount| ≤ cap * depth) :
    clipMomentum cap depth amount = amount := by
  obtain ⟨hlower, hupper⟩ := abs_le.mp hcone
  simp only [clipMomentum, max_eq_left hdepth, max_eq_right hlower, min_eq_right hupper]

/-- A change of inventory or amount changes the projected amount by at most
its maximum coordinate change after conversion to material units. -/
theorem clipMomentum_abs_sub_le (h k a b : ℝ) {cap : ℝ} (hcap : 0 ≤ cap) :
    |clipMomentum cap h a - clipMomentum cap k b| ≤ max |a - b| (cap * |h - k|) := by
  let upperH := cap * max h 0
  let upperK := cap * max k 0
  let radius := max |a - b| (cap * |h - k|)
  have hupper : |upperH - upperK| ≤ cap * |h - k| := by
    dsimp only [upperH, upperK]
    rw [← mul_sub, abs_mul, abs_of_nonneg hcap]
    exact mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs h k 0) hcap
  have hlower : |(-upperH) - (-upperK)| ≤ cap * |h - k| := by
    rw [neg_sub_neg, abs_sub_comm upperK upperH]
    exact hupper
  have hmax : |max (-upperH) a - max (-upperK) b| ≤ radius :=
    (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (hlower.trans (le_max_right _ _)) (le_max_left _ _))
  change |min upperH (max (-upperH) a) - min upperK (max (-upperK) b)| ≤ radius
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hupper.trans (le_max_right _ _)) hmax)

#print axioms reconstructedDepth_abs_sub_le
#print axioms weighted_donorFraction_abs_sub_le
#print axioms reconstructedMomentum_abs_sub_le
#print axioms weighted_concentration_abs_sub_le
#print axioms reconstructedKinetic_abs_sub_le
#print axioms dry_reconstructed_terms
#print axioms clipMomentum_abs_le
#print axioms clipMomentum_eq
#print axioms clipMomentum_abs_sub_le

end GeoLean.Numerics.InventoryReconstruction
