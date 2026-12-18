import GeoLean.Numerics.ConservativeUniformization
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Conditional time-discretization errors for conservative compartments

Each physical propagator and local Duhamel majorant is a supplied
premise. The scalar timing moments, accumulation and outlet projection
do not establish an application's physical coefficients or dynamics.
-/

namespace GeoLean.Numerics.CompartmentContinuousError

open MeasureTheory Set ConservativeCompartmentSeries
open scoped BigOperators Interval

variable {Cell : Type*} [Fintype Cell]

def gap (first second : Cell → ℝ) : ℝ :=
  ∑ i, |first i - second i|

private theorem gap_triangle (x y z : Cell → ℝ) : gap x z ≤ gap x y + gap y z := by
  unfold gap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [show x i - z i = (x i - y i) + (y i - z i) by ring]
  exact abs_add_le _ _

private def complete (kernel : Cell → Cell → ℝ) : Option Cell → Option Cell → ℝ
  | some i, some j => kernel i j
  | some _, none => 0
  | none, some j => 1 - ∑ i, kernel i j
  | none, none => 1

private theorem complete_nonnegative (kernel : Cell → Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (column : ∀ j, (∑ i, kernel i j) ≤ 1)
    (i j : Option Cell) : 0 ≤ complete kernel i j := by
  cases i with
  | none =>
    cases j with
    | none => exact zero_le_one
    | some j => exact sub_nonneg.mpr (column j)
  | some i =>
    cases j with
    | none => exact le_rfl
    | some j => exact positive i j

private theorem complete_column (kernel : Cell → Cell → ℝ) (j : Option Cell) :
    (∑ i, complete kernel i j) = 1 := by
  rw [Fintype.sum_option]
  cases j <;> simp [complete]

private theorem complete_live (kernel : Cell → Cell → ℝ) (x : Cell → ℝ) (i : Cell) :
    transition (complete kernel) (fun j => j.elim 0 x) (some i) = transition kernel x i := by
  unfold transition
  rw [Fintype.sum_option]
  simp [complete]

/-- Preserve exterior losses by routing missing column mass to a passive
coordinate before applying the unit-column contraction. -/
theorem substochastic_gap_nonexpansive (kernel : Cell → Cell → ℝ) (x y : Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (column : ∀ j, (∑ i, kernel i j) ≤ 1) :
    gap (transition kernel x) (transition kernel y) ≤ gap x y := by
  have h := ConservativeUniformization.transition_l1_nonexpansive (complete kernel)
    (fun j => j.elim 0 x) (fun j => j.elim 0 y)
    (complete_nonnegative kernel positive column) (complete_column kernel)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, complete_live, sub_self,
    abs_zero, zero_add] at h
  have exterior := abs_nonneg (transition (complete kernel) (fun j => j.elim 0 x) none -
    transition (complete kernel) (fun j => j.elim 0 y) none)
  unfold gap
  linarith only [h, exterior]

/-- The source amount available by the closing instant does not imply a
uniform rate. Keep both timing classes in the local defect. -/
noncomputable def localDefect (h L M uniform amountOnly : ℝ) : ℝ :=
  h ^ 2 * L ^ 2 * M / 2 + h * L * (uniform / 2 + amountOnly)

theorem uniform_backward_moment (h rate : ℝ) :
    (∫ t in (0 : ℝ)..h, (h - t) * rate) = h ^ 2 * rate / 2 := by
  have line : (fun t : ℝ => (h - t) * rate) = fun t => h * rate - rate * t := by
    funext t
    ring
  have linear : IntervalIntegrable (fun t => rate * t) volume 0 h :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [line, intervalIntegral.integral_sub intervalIntegrable_const linear,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
  ring

theorem amount_only_backward_moment (b : ℝ → ℝ) (h amount : ℝ) (clock : 0 ≤ h)
    (nonnegative : ∀ t ∈ Icc 0 h, 0 ≤ b t)
    (integrable : IntervalIntegrable b volume 0 h)
    (momentIntegrable : IntervalIntegrable (fun t => (h - t) * b t) volume 0 h)
    (total : (∫ t in (0 : ℝ)..h, b t) ≤ amount) :
    (∫ t in (0 : ℝ)..h, (h - t) * b t) ≤ h * amount := by
  have upper := intervalIntegral.integral_mono_on clock momentIntegrable (integrable.const_mul h)
    (fun t ht => mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) (nonnegative t ht))
  rw [intervalIntegral.integral_const_mul] at upper
  exact upper.trans (mul_le_mul_of_nonneg_left total clock)

/-- The Duhamel and homogeneous propagator norm estimates enter through
the integral majorant. Only the uniform source earns a factor of one half. -/
theorem local_defect_of_integral_majorant (b : ℝ → ℝ) (error h L M uniformRate amountOnly : ℝ)
    (clock : 0 ≤ h) (operatorNonnegative : 0 ≤ L)
    (nonnegative : ∀ t ∈ Icc 0 h, 0 ≤ b t)
    (integrable : IntervalIntegrable b volume 0 h)
    (momentIntegrable : IntervalIntegrable (fun t => (h - t) * b t) volume 0 h)
    (total : (∫ t in (0 : ℝ)..h, b t) ≤ amountOnly)
    (majorant : error ≤ L ^ 2 * M * (∫ t in (0 : ℝ)..h, t) +
      L * ((∫ t in (0 : ℝ)..h, (h - t) * uniformRate) + ∫ t in (0 : ℝ)..h, (h - t) * b t)) :
    error ≤ localDefect h L M (h * uniformRate) amountOnly := by
  rw [uniform_backward_moment, integral_id] at majorant
  have moments := amount_only_backward_moment b h amountOnly clock nonnegative integrable momentIntegrable total
  calc
    _ ≤ L ^ 2 * M * ((h ^ 2 - 0 ^ 2) / 2) +
        L * (h ^ 2 * uniformRate / 2 + h * amountOnly) :=
      majorant.trans (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left moments _) operatorNonnegative) _)
    _ = _ := by unfold localDefect; ring

theorem one_slab (kernel : Cell → Cell → ℝ) (physicalOpening heldOpening heldClosing input : Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (column : ∀ j, (∑ i, kernel i j) ≤ 1)
    (defect : ℝ)
    (sameOpeningDefect : gap (fun i => transition kernel heldOpening i + input i) heldClosing ≤ defect) :
    gap (fun i => transition kernel physicalOpening i + input i) heldClosing ≤
      gap physicalOpening heldOpening + defect := by
  have transported :
      gap (fun i => transition kernel physicalOpening i + input i)
        (fun i => transition kernel heldOpening i + input i) ≤ gap physicalOpening heldOpening := by
    simpa only [gap, add_sub_add_right_eq_sub] using
      substochastic_gap_nonexpansive kernel physicalOpening heldOpening positive column
  exact (gap_triangle _ _ _).trans (add_le_add transported sameOpeningDefect)

theorem accumulated_defects (error defect : ℕ → ℝ) (n : ℕ)
    (steps : ∀ i < n, error (i + 1) ≤ error i + defect i) :
    error n ≤ error 0 + ∑ i ∈ Finset.range n, defect i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have previous := ih (fun i hi => steps i (hi.trans (Nat.lt_succ_self n)))
    rw [Finset.sum_range_succ]
    linarith only [previous, steps n (Nat.lt_succ_self n)]

theorem trace_error (physical held input : ℕ → Cell → ℝ) (kernel : ℕ → Cell → Cell → ℝ)
    (h L M uniform amountOnly : ℕ → ℝ) (n : ℕ)
    (positive : ∀ k < n, ∀ i j, 0 ≤ kernel k i j)
    (column : ∀ k < n, ∀ j, (∑ i, kernel k i j) ≤ 1)
    (flowUpdate : ∀ k < n, physical (k + 1) = fun i => transition (kernel k) (physical k) i + input k i)
    (sameOpeningDefect : ∀ k < n, gap (fun i => transition (kernel k) (held k) i + input k i) (held (k + 1)) ≤
      localDefect (h k) (L k) (M k) (uniform k) (amountOnly k)) :
    gap (physical n) (held n) ≤ gap (physical 0) (held 0) +
      ∑ k ∈ Finset.range n, localDefect (h k) (L k) (M k) (uniform k) (amountOnly k) := by
  refine accumulated_defects (fun k => gap (physical k) (held k))
    (fun k => localDefect (h k) (L k) (M k) (uniform k) (amountOnly k)) n ?_
  intro k hk
  dsimp only
  rw [flowUpdate k hk]
  exact one_slab (kernel k) (physical k) (held k) (held (k + 1)) (input k)
    (positive k hk) (column k hk) _ (sameOpeningDefect k hk)

theorem defect_sum_le_max_step (h L M uniform amountOnly : ℕ → ℝ) (n : ℕ)
    (H Lmax Mmax : ℝ) (mesh : 0 ≤ H)
    (nonnegative : ∀ i < n, 0 ≤ h i ∧ 0 ≤ L i ∧ 0 ≤ M i ∧ 0 ≤ uniform i ∧ 0 ≤ amountOnly i)
    (ceiling : ∀ i < n, h i ≤ H ∧ L i ≤ Lmax ∧ M i ≤ Mmax) :
    (∑ i ∈ Finset.range n, localDefect (h i) (L i) (M i) (uniform i) (amountOnly i)) ≤
      H * (Lmax ^ 2 * Mmax / 2 * (∑ i ∈ Finset.range n, h i) +
        Lmax * ((∑ i ∈ Finset.range n, uniform i) / 2 + ∑ i ∈ Finset.range n, amountOnly i)) := by
  calc
    _ ≤ ∑ i ∈ Finset.range n,
        ((H * (Lmax ^ 2 * Mmax / 2)) * h i + (H * Lmax / 2) * uniform i + (H * Lmax) * amountOnly i) := by
      apply Finset.sum_le_sum
      intro i hi
      have earlier := Finset.mem_range.mp hi
      obtain ⟨hpos, Lpos, Mpos, upos, apos⟩ := nonnegative i earlier
      obtain ⟨hle, Lle, Mle⟩ := ceiling i earlier
      have hsq : h i ^ 2 ≤ H * h i := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hle hpos
      have Lsq : L i ^ 2 ≤ Lmax ^ 2 := pow_le_pow_left₀ Lpos Lle 2
      have hL : h i ^ 2 * L i ^ 2 ≤ (H * h i) * Lmax ^ 2 :=
        mul_le_mul hsq Lsq (sq_nonneg _) (mul_nonneg mesh hpos)
      have hom := div_le_div_of_nonneg_right
        (mul_le_mul hL Mle Mpos (mul_nonneg (mul_nonneg mesh hpos) (sq_nonneg _)))
        (by norm_num : (0 : ℝ) ≤ 2)
      have force := mul_le_mul_of_nonneg_right (mul_le_mul hle Lle Lpos mesh)
        (add_nonneg (div_nonneg upos (by norm_num : (0 : ℝ) ≤ 2)) apos)
      unfold localDefect
      calc
        _ ≤ (H * h i * Lmax ^ 2) * Mmax / 2 +
            (H * Lmax) * (uniform i / 2 + amountOnly i) := add_le_add hom force
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem error_le_max_step_of_local (error h L M uniform amountOnly : ℕ → ℝ) (n : ℕ)
    (H Lmax Mmax T uniformTotal amountTotal : ℝ) (mesh : 0 ≤ H) (sameOpening : error 0 = 0)
    (steps : ∀ i < n, error (i + 1) ≤ error i + localDefect (h i) (L i) (M i) (uniform i) (amountOnly i))
    (nonnegative : ∀ i < n, 0 ≤ h i ∧ 0 ≤ L i ∧ 0 ≤ M i ∧ 0 ≤ uniform i ∧ 0 ≤ amountOnly i)
    (ceiling : ∀ i < n, h i ≤ H ∧ L i ≤ Lmax ∧ M i ≤ Mmax)
    (timeTotal : (∑ i ∈ Finset.range n, h i) = T)
    (uniformSum : (∑ i ∈ Finset.range n, uniform i) = uniformTotal)
    (amountSum : (∑ i ∈ Finset.range n, amountOnly i) = amountTotal) :
    error n ≤ H * (Lmax ^ 2 * Mmax / 2 * T + Lmax * (uniformTotal / 2 + amountTotal)) := by
  have errors := accumulated_defects error (fun i => localDefect (h i) (L i) (M i) (uniform i) (amountOnly i))
    n steps
  rw [sameOpening, zero_add] at errors
  have defects := defect_sum_le_max_step h L M uniform amountOnly n H Lmax Mmax mesh nonnegative ceiling
  rw [timeTotal, uniformSum, amountSum] at defects
  exact errors.trans defects

theorem partial_movement (opening current : Cell → ℝ) (velocity : Cell → ℝ → ℝ)
    (extraSpeed : ℝ → ℝ) (elapsed slope amountOnly : ℝ) (clock : 0 ≤ elapsed)
    (integrable : ∀ i, IntervalIntegrable (velocity i) volume 0 elapsed)
    (extraIntegrable : IntervalIntegrable extraSpeed volume 0 elapsed)
    (balance : ∀ i, current i - opening i = ∫ t in (0 : ℝ)..elapsed, velocity i t)
    (speed : ∀ t ∈ Icc 0 elapsed, (∑ i, |velocity i t|) ≤ slope + extraSpeed t)
    (extraTotal : (∫ t in (0 : ℝ)..elapsed, extraSpeed t) ≤ amountOnly) :
    gap current opening ≤ elapsed * slope + amountOnly := by
  have fixed : IntervalIntegrable (fun _ => slope) volume 0 elapsed := intervalIntegrable_const
  have integrableSum (indices : Finset Cell) :
      IntervalIntegrable (fun t => ∑ i ∈ indices, |velocity i t|) volume 0 elapsed := by
    classical
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert i indices fresh ih =>
      simp only [Finset.sum_insert fresh]
      exact (integrable i).abs.add ih
  calc
    _ = ∑ i, |∫ t in (0 : ℝ)..elapsed, velocity i t| := by
      simp only [gap, balance]
    _ ≤ ∑ i, ∫ t in (0 : ℝ)..elapsed, |velocity i t| :=
      Finset.sum_le_sum (fun _ _ => intervalIntegral.abs_integral_le_integral_abs clock)
    _ = ∫ t in (0 : ℝ)..elapsed, ∑ i, |velocity i t| := by
      rw [intervalIntegral.integral_finset_sum (fun i _ => (integrable i).abs)]
    _ ≤ ∫ t in (0 : ℝ)..elapsed, slope + extraSpeed t :=
      intervalIntegral.integral_mono_on clock (integrableSum Finset.univ) (fixed.add extraIntegrable) speed
    _ ≤ _ := by
      rw [intervalIntegral.integral_add fixed extraIntegrable, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero]
      exact add_le_add_left extraTotal _

/-- Same rate on the physical and held stock. The mathematical opening
comparison needs no full-slab amount charge at elapsed time zero. -/
theorem point_outlet (physical held : Cell → ℝ) (donor : Cell) (rate rateUpper : ℝ)
    (nonnegative : 0 ≤ rate) (upper : rate ≤ rateUpper) :
    |rate * physical donor - rate * held donor| ≤ rateUpper * gap physical held := by
  rw [← mul_sub, abs_mul, abs_of_nonneg nonnegative]
  apply (mul_le_mul_of_nonneg_right upper (abs_nonneg _)).trans
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => abs_nonneg (physical i - held i)) (Finset.mem_univ donor))
    (nonnegative.trans upper)

theorem outlet_after_movement (physicalOpening physicalAt held : Cell → ℝ) (donor : Cell)
    (rate rateUpper openingError elapsed slope amountOnly : ℝ)
    (nonnegative : 0 ≤ rate) (upper : rate ≤ rateUpper)
    (opening : gap physicalOpening held ≤ openingError)
    (movement : gap physicalAt physicalOpening ≤ elapsed * slope + amountOnly) :
    |rate * physicalAt donor - rate * held donor| ≤
      rateUpper * (openingError + elapsed * slope + amountOnly) := by
  apply (point_outlet physicalAt held donor rate rateUpper nonnegative upper).trans
  apply mul_le_mul_of_nonneg_left _ (nonnegative.trans upper)
  exact (gap_triangle physicalAt physicalOpening held).trans
    (by linarith only [opening, movement])

/-- Integrate the affine elapsed-time envelope exactly on the part of
one slab used by an outlet observable. Times are offsets from opening. -/
theorem outlet_integral_bound (error : ℝ → ℝ) (a b rateUpper openingError slope amountOnly : ℝ)
    (ordered : a ≤ b) (integrable : IntervalIntegrable error volume a b)
    (bounds : ∀ t ∈ Icc a b, |error t| ≤ rateUpper * (openingError + slope * t + amountOnly)) :
    |∫ t in a..b, error t| ≤ (b - a) * rateUpper * (openingError + slope * ((a + b) / 2) + amountOnly) := by
  let cap : ℝ → ℝ := fun t => rateUpper * (openingError + (slope * t) + amountOnly)
  have continuous : Continuous cap := continuous_const.mul
    ((continuous_const.add (continuous_const.mul continuous_id)).add continuous_const)
  have lower := intervalIntegral.integral_mono_on ordered (continuous.neg.intervalIntegrable a b) integrable
    (fun t ht => (abs_le.mp (bounds t ht)).1)
  have upper := intervalIntegral.integral_mono_on ordered integrable (continuous.intervalIntegrable a b)
    (fun t ht => (abs_le.mp (bounds t ht)).2)
  rw [intervalIntegral.integral_neg] at lower
  have capIntegral : (∫ t in a..b, cap t) =
      (b - a) * rateUpper * (openingError + slope * ((a + b) / 2) + amountOnly) := by
    have affine : cap = fun t => rateUpper * (openingError + amountOnly) + (rateUpper * slope) * t := by
      funext t
      dsimp [cap]
      ring
    have linear : IntervalIntegrable (fun t => (rateUpper * slope) * t) volume a b :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [affine, intervalIntegral.integral_add intervalIntegrable_const linear,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
    ring
  exact (abs_le.mpr ⟨lower, upper⟩).trans_eq capIntegral

/-- Recombine the disjoint slab pieces of one mean using their exact
support fractions. The supplied identity binds the mean differences. -/
theorem outlet_mean_bound {Slab : Type*} (pieces : Finset Slab) (difference duration radius : Slab → ℝ)
    (total observed held : ℝ) (positive : 0 < total)
    (identity : observed - held = (∑ i ∈ pieces, difference i) / total)
    (each : ∀ i ∈ pieces, |difference i| ≤ duration i * radius i) :
    |observed - held| ≤ ∑ i ∈ pieces, (duration i / total) * radius i := by
  rw [identity, abs_div, abs_of_pos positive]
  calc
    _ ≤ (∑ i ∈ pieces, duration i * radius i) / total :=
      div_le_div_of_nonneg_right
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum each)) positive.le
    _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)

#print axioms substochastic_gap_nonexpansive
#print axioms local_defect_of_integral_majorant
#print axioms trace_error
#print axioms defect_sum_le_max_step
#print axioms error_le_max_step_of_local
#print axioms partial_movement
#print axioms outlet_integral_bound
#print axioms outlet_mean_bound

end GeoLean.Numerics.CompartmentContinuousError
