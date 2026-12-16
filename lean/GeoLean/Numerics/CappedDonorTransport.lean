import GeoLean.Numerics.InventoryReconstruction

/-!
# Capped donor transport through zero inventory

The root-weighted potential, clipping of an exchange rate, dry-state
momentum transport, and midpoint error bounds are local statements. They
apply to a conservative interface between two reservoirs with explicit
inventory and speed caps. They do not assert existence of a coupled path.
-/

namespace GeoLean.Numerics.CappedDonorTransport

open GeoLean.Numerics.InventoryReconstruction

/-- A nonnegative potential equal to an inventory times its gravity wave speed. -/
noncomputable def rootPotential (factor depth : ℝ) : ℝ :=
  depth * Real.sqrt (factor * depth)

private theorem rootPotential_increment
    {factor h k waveCap : ℝ} (hf : 0 < factor) (hk : 0 ≤ k) (hkh : k ≤ h)
    (hcap : Real.sqrt (factor * h) ≤ waveCap) :
    0 ≤ rootPotential factor h - rootPotential factor k ∧
      rootPotential factor h - rootPotential factor k ≤ (3 * waveCap / 2) * (h - k) := by
  let a := Real.sqrt (factor * h)
  let b := Real.sqrt (factor * k)
  have hh := hk.trans hkh
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hba : b ≤ a := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkh hf.le)
  have hba' : 0 ≤ a - b := sub_nonneg.mpr hba
  have hdiff : 0 ≤ h - k := sub_nonneg.mpr hkh
  have ha2 : a ^ 2 = factor * h := Real.sq_sqrt (mul_nonneg hf.le hh)
  have hb2 : b ^ 2 = factor * k := Real.sq_sqrt (mul_nonneg hf.le hk)
  have hfactor : factor * (h - k) = a ^ 2 - b ^ 2 := by rw [mul_sub, ← ha2, ← hb2]
  have hchange : k * (a - b) ≤ b * (h - k) / 2 := by
    apply (mul_le_mul_iff_right₀ hf).mp
    calc
      factor * (k * (a - b)) = b ^ 2 * (a - b) := by rw [← mul_assoc, ← hb2]
      _ ≤ b * (a ^ 2 - b ^ 2) / 2 := by
        nlinarith only [mul_nonneg hb (sq_nonneg (a - b))]
      _ = factor * (b * (h - k) / 2) := by rw [← hfactor]; ring
  have gap : h * a - k * b = (h - k) * a + k * (a - b) := by ring
  change 0 ≤ h * a - k * b ∧ h * a - k * b ≤ _
  rw [gap]
  constructor
  · exact add_nonneg (mul_nonneg hdiff ha) (mul_nonneg hk hba')
  · have hfirst : (h - k) * a ≤ (h - k) * waveCap :=
      mul_le_mul_of_nonneg_left hcap hdiff
    have hsecond : b * (h - k) ≤ waveCap * (h - k) :=
      mul_le_mul_of_nonneg_right (hba.trans hcap) hdiff
    calc
      _ ≤ (h - k) * waveCap + b * (h - k) / 2 := add_le_add hfirst hchange
      _ ≤ (h - k) * waveCap + waveCap * (h - k) / 2 :=
        add_le_add_left (div_le_div_of_nonneg_right hsecond (by norm_num)) _
      _ = _ := by ring

/-- The root-weighted potential is Lipschitz on a bounded dry-to-wet domain.
The slope uses an upper bound on the wave speed, without a positive lower depth. -/
theorem rootPotential_abs_sub_le {factor h k waveCap : ℝ}
    (hf : 0 < factor) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hcap : Real.sqrt (factor * h) ≤ waveCap) (kcap : Real.sqrt (factor * k) ≤ waveCap) :
    |rootPotential factor h - rootPotential factor k| ≤ (3 * waveCap / 2) * |h - k| := by
  rcases le_total k h with hkh | hhk
  · have bound := rootPotential_increment hf hk hkh hcap
    simpa only [abs_of_nonneg bound.1, abs_of_nonneg (sub_nonneg.mpr hkh)] using bound.2
  · rw [abs_sub_comm (rootPotential factor h), abs_sub_comm h]
    have bound := rootPotential_increment hf hh hhk kcap
    simpa only [abs_of_nonneg bound.1, abs_of_nonneg (sub_nonneg.mpr hhk)] using bound.2

/-- Clip a signed transfer or one of its directed parts to a given range. -/
noncomputable def clamp (lower upper x : ℝ) : ℝ := min upper (max lower x)

theorem clamp_abs_sub_le (lower upper x y : ℝ) :
    |clamp lower upper x - clamp lower upper y| ≤ |x - y| := by
  unfold clamp
  have hmax : |max lower x - max lower y| ≤ |x - y| := by
    simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))]
      using abs_max_sub_max_le_max lower x lower y
  refine (abs_min_sub_min_le_max upper _ upper _).trans ?_
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) hmax

/-- A positive transfer from a donor is bounded by that donor's inventory
times an upper rate per unit inventory. The receiver cannot increase the debit. -/
theorem capped_donor_rate_le {factor donorDepth donorHead receiverHead coefficient capacity waveCap : ℝ}
    (hf : 0 ≤ factor) (hh : 0 ≤ donorHead) (hreceiver : 0 ≤ receiverHead)
    (hhead : donorHead ≤ donorDepth) (hcoeff : 0 ≤ coefficient)
    (hc : Real.sqrt (factor * donorHead) ≤ waveCap) :
    clamp 0 capacity (coefficient * (rootPotential factor donorHead -
        rootPotential factor receiverHead)) ≤ coefficient * waveCap * donorDepth := by
  have hp : 0 ≤ rootPotential factor receiverHead := mul_nonneg hreceiver (Real.sqrt_nonneg _)
  have hc' : 0 ≤ waveCap := (Real.sqrt_nonneg (factor * donorHead)).trans hc
  have hb : rootPotential factor donorHead ≤ waveCap * donorDepth := by
    unfold rootPotential
    calc
      _ ≤ donorHead * waveCap := mul_le_mul_of_nonneg_left hc hh
      _ = waveCap * donorHead := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hhead hc'
  have hd : 0 ≤ donorDepth := hh.trans hhead
  unfold clamp
  apply (min_le_right _ _).trans
  apply max_le (mul_nonneg (mul_nonneg hcoeff hc') hd)
  calc
    _ ≤ coefficient * rootPotential factor donorHead :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hp) hcoeff
    _ ≤ coefficient * (waveCap * donorDepth) := mul_le_mul_of_nonneg_left hb hcoeff
    _ = _ := by ring

private theorem concentration_abs_le {depth q speed : ℝ}
    (hspeed : 0 ≤ speed) (hcone : |q| ≤ speed * depth) :
    |concentration depth q| ≤ speed := by
  by_cases hwet : 0 < depth
  · rw [concentration, if_pos hwet, abs_div, abs_of_pos hwet]
    exact (div_le_iff₀ hwet).2 hcone
  · simpa only [concentration, if_neg hwet, abs_zero] using hspeed

private theorem directionalMomentum_abs_sub_le_of_le
    {h k a b r s speed debitCap : ℝ}
    (hk : 0 ≤ k) (hkh : k ≤ h) (hv : 0 ≤ speed) (hd : 0 ≤ debitCap)
    (ha : |a| ≤ speed * h) (hb : |b| ≤ speed * k)
    (hs : 0 ≤ s) (hsCap : s ≤ debitCap * k) :
    |r * concentration h a - s * concentration k b| ≤
      speed * |r - s| + debitCap * (|a - b| + speed * (h - k)) := by
  let u := concentration h a
  let v := concentration k b
  have hvel := concentration_abs_le hv ha
  have hdelta := weighted_concentration_abs_sub_le hk hkh hv ha hb
  have first : |(r - s) * u| ≤ speed * |r - s| := by
    rw [abs_mul, mul_comm speed]
    exact mul_le_mul_of_nonneg_left hvel (abs_nonneg _)
  have second : |s * (u - v)| ≤ debitCap * (|a - b| + speed * (h - k)) := by
    rw [abs_mul, abs_of_nonneg hs]
    calc
      _ ≤ (debitCap * k) * |u - v| := mul_le_mul_of_nonneg_right hsCap (abs_nonneg _)
      _ = debitCap * (k * |u - v|) := by ring
      _ ≤ debitCap * (|a - b| + (h - k) * speed) := mul_le_mul_of_nonneg_left hdelta hd
      _ = _ := by ring
  change |r * u - s * v| ≤ _
  calc
    _ = |(r - s) * u + s * (u - v)| := by congr 1; ring
    _ ≤ |(r - s) * u| + |s * (u - v)| := abs_add_le _ _
    _ ≤ _ := add_le_add first second

/-- Carry a momentum component by a nonnegative, inventory-bounded debit.
The bound extends through dry states and does not divide by a minimum depth. -/
theorem directionalMomentum_abs_sub_le {h k a b r s speed debitCap : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hv : 0 ≤ speed) (hd : 0 ≤ debitCap)
    (ha : |a| ≤ speed * h) (hb : |b| ≤ speed * k)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrCap : r ≤ debitCap * h) (hsCap : s ≤ debitCap * k) :
    |r * concentration h a - s * concentration k b| ≤
      speed * |r - s| + debitCap * (|a - b| + speed * |h - k|) := by
  rcases le_total k h with hkh | hhk
  · rw [abs_of_nonneg (sub_nonneg.mpr hkh)]
    exact directionalMomentum_abs_sub_le_of_le hk hkh hv hd ha hb hs hsCap
  · rw [abs_sub_comm (r * concentration h a), abs_sub_comm r, abs_sub_comm a, abs_sub_comm h,
        abs_of_nonneg (sub_nonneg.mpr hhk)]
    exact directionalMomentum_abs_sub_le_of_le hh hhk hv hd hb ha hr hrCap

/-- The two nonnegative portions of a signed rate encode the rate exactly. -/
theorem positivePart_sub_negativePart (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · have hx : x ≤ 0 := le_of_not_ge h
    rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

/-- Splitting the signed rate into two directed rates preserves absolute variation,
including when the donor changes. -/
theorem directed_rate_abs_sub_sum (x y : ℝ) :
    |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| = |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max h le_rfl)),
        abs_of_nonpos (sub_nonpos.mpr (max_le_max (neg_le_neg h) le_rfl)),
        abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [positivePart_sub_negativePart x, positivePart_sub_negativePart y]
  · rw [abs_of_nonpos (sub_nonpos.mpr (max_le_max h le_rfl)),
        abs_of_nonneg (sub_nonneg.mpr (max_le_max (neg_le_neg h) le_rfl)),
        abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [positivePart_sub_negativePart x, positivePart_sub_negativePart y]

/-- Combine independently bounded changes of the two directed impulses.
The sum uses the larger rate gain because the variations of the two directed
rates add up to the variation of the signed rate. -/
theorem paired_directionalMomentum_abs_sub_le
    (r s first first' second second' firstSpeed secondSpeed firstDefect secondDefect : ℝ)
    (hfirst : |first - first'| ≤ firstSpeed * |max r 0 - max s 0| + firstDefect)
    (hsecond : |second - second'| ≤ secondSpeed * |max (-r) 0 - max (-s) 0| + secondDefect) :
    |(first - second) - (first' - second')| ≤
      max firstSpeed secondSpeed * |r - s| + firstDefect + secondDefect := by
  let p := |max r 0 - max s 0|
  let n := |max (-r) 0 - max (-s) 0|
  let cap := max firstSpeed secondSpeed
  have hrate : p + n = |r - s| := directed_rate_abs_sub_sum r s
  have hp : firstSpeed * p ≤ cap * p := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have hn : secondSpeed * n ≤ cap * n := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  calc
    _ = |(first - first') - (second - second')| := by congr 1; ring
    _ ≤ |first - first'| + |second - second'| := abs_sub _ _
    _ ≤ (firstSpeed * p + firstDefect) + (secondSpeed * n + secondDefect) := add_le_add hfirst hsecond
    _ ≤ (cap * p + firstDefect) + (cap * n + secondDefect) :=
      add_le_add (add_le_add_right hp _) (add_le_add_right hn _)
    _ = cap * (p + n) + firstDefect + secondDefect := by ring
    _ = _ := by rw [hrate]

/-- Signed momentum carried by the donor selected by the sign of the rate. -/
noncomputable def upwindMomentum (rate leftVelocity rightVelocity : ℝ) : ℝ :=
  max rate 0 * leftVelocity - max (-rate) 0 * rightVelocity

/-- At a fixed opening state, a rate error is multiplied by at most the larger
of the two donor speed bounds, even across a change of direction. -/
theorem upwindMomentum_abs_sub_le (r s u v velocityCap : ℝ)
    (hu : |u| ≤ velocityCap) (hv : |v| ≤ velocityCap) :
    |upwindMomentum r u v - upwindMomentum s u v| ≤ velocityCap * |r - s| := by
  let left := max r 0 - max s 0
  let right := max (-r) 0 - max (-s) 0
  have first : |left * u| ≤ velocityCap * |left| := by
    rw [abs_mul, mul_comm velocityCap]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have second : |right * v| ≤ velocityCap * |right| := by
    rw [abs_mul, mul_comm velocityCap]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  calc
    _ = |left * u - right * v| := by
      dsimp only [upwindMomentum, left, right]
      congr 1
      ring
    _ ≤ |left * u| + |right * v| := abs_sub _ _
    _ ≤ velocityCap * |left| + velocityCap * |right| := add_le_add first second
    _ = velocityCap * |r - s| := by
      rw [← mul_add]
      exact congrArg (fun x => velocityCap * x) (directed_rate_abs_sub_sum r s)

/-- The error from the midpoint of a closed bracket is bounded by half its width. -/
theorem midpointRadius {lower upper realValue : ℝ}
    (hlo : lower ≤ realValue) (hhi : realValue ≤ upper) :
    |(lower + upper) / 2 - realValue| ≤ (upper - lower) / 2 := by
  apply abs_le.mpr
  constructor <;> linarith only [hlo, hhi]

/-- Bracket both wave speeds at the same opening and choose the two midpoints.
The resulting error bound survives clipping of the signed difference. -/
theorem clamped_midpoint_rate_error
    (lower upper lWeight rWeight lLo lHi rLo rHi lTrue rTrue : ℝ)
    (hlWeight : 0 ≤ lWeight) (hrWeight : 0 ≤ rWeight)
    (hlLo : lLo ≤ lTrue) (hlHi : lTrue ≤ lHi)
    (hrLo : rLo ≤ rTrue) (hrHi : rTrue ≤ rHi) :
    |clamp lower upper (lWeight * ((lLo + lHi) / 2) - rWeight * ((rLo + rHi) / 2)) -
      clamp lower upper (lWeight * lTrue - rWeight * rTrue)| ≤
      lWeight * ((lHi - lLo) / 2) + rWeight * ((rHi - rLo) / 2) := by
  refine (clamp_abs_sub_le lower upper _ _).trans ?_
  calc
    _ = |lWeight * ((lLo + lHi) / 2 - lTrue) -
        rWeight * ((rLo + rHi) / 2 - rTrue)| := by congr 1; ring
    _ ≤ |lWeight * ((lLo + lHi) / 2 - lTrue)| +
        |rWeight * ((rLo + rHi) / 2 - rTrue)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hlWeight, abs_of_nonneg hrWeight]
      exact add_le_add (mul_le_mul_of_nonneg_left (midpointRadius hlLo hlHi) hlWeight)
        (mul_le_mul_of_nonneg_left (midpointRadius hrLo hrHi) hrWeight)

#print axioms rootPotential_abs_sub_le
#print axioms clamp_abs_sub_le
#print axioms capped_donor_rate_le
#print axioms directionalMomentum_abs_sub_le
#print axioms directed_rate_abs_sub_sum
#print axioms paired_directionalMomentum_abs_sub_le
#print axioms upwindMomentum_abs_sub_le
#print axioms clamped_midpoint_rate_error

end GeoLean.Numerics.CappedDonorTransport
