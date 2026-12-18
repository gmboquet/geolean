import GeoLean.Numerics.NonlinearCompartmentStability

/-! Fixed-box stability of a conservative held update and the conditional
nonuniform-mesh error with a bounded rational perturbation. -/
namespace GeoLean.Numerics.ConservativeHoldEulerError

open Set
open scoped BigOperators
open CompartmentContinuousError (gap)
open NonlinearCompartmentStability
  (box_weighted_nonexpansive temporal_sum_le_max_step trace_gap weightedGap weightedMass)

variable {Cell : Type*} [Fintype Cell]

def holdStep (rate : (Cell → ℝ) → Cell → ℝ) (duration : ℝ) (stock : Cell → ℝ) (cell : Cell) : ℝ :=
  stock cell + duration * rate stock cell

/-- Only the opposing signed contributions enter the total balance. -/
theorem paired_rate_sum_zero (flux : Cell → Cell → ℝ)
    (opposite : ∀ i j, flux i j = -flux j i) : (∑ i, ∑ j, flux i j) = 0 := by
  have reverse : (∑ i, ∑ j, flux i j) = -(∑ i, ∑ j, flux i j) := by
    calc
      _ = ∑ j, ∑ i, flux i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -flux j i :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => opposite i j
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith only [reverse]

theorem paired_hold_preserves_volume (flux : (Cell → ℝ) → Cell → Cell → ℝ)
    (opposite : ∀ stock i j, flux stock i j = -flux stock j i)
    (duration : ℝ) (stock : Cell → ℝ) :
    (∑ i, holdStep (fun x j => ∑ k, flux x j k) duration stock i) = ∑ i, stock i := by
  unfold holdStep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, paired_rate_sum_zero (flux stock) (opposite stock),
    mul_zero, add_zero]

/-- On ordered states, gains in neighboring coordinates cannot make the
net loss larger than the reviewed own-coordinate slope. A hold CFL on
that slope gives the coordinate order for the full explicit step. -/
theorem hold_step_monotoneOn (rate : (Cell → ℝ) → Cell → ℝ)
    {lower upper slope : Cell → ℝ} {duration : ℝ} (clock : 0 ≤ duration)
    (holdCFL : ∀ i, duration * slope i ≤ 1)
    (loss : ∀ x ∈ Icc lower upper, ∀ y ∈ Icc lower upper, x ≤ y →
      ∀ i, rate x i - rate y i ≤ slope i * (y i - x i)) :
    MonotoneOn (holdStep rate duration) (Icc lower upper) := by
  intro x xBox y yBox ordered i
  have debit :
      duration * (rate x i - rate y i) ≤ y i - x i := by
    calc
      _ ≤ duration * (slope i * (y i - x i)) :=
        mul_le_mul_of_nonneg_left (loss x xBox y yBox ordered i) clock
      _ = (duration * slope i) * (y i - x i) := by ring
      _ ≤ 1 * (y i - x i) :=
        mul_le_mul_of_nonneg_right (holdCFL i) (sub_nonneg.mpr (ordered i))
      _ = _ := one_mul _
  unfold holdStep
  nlinarith only [debit]

/-- Coordinate minima and maxima stay in the comparison box. Conservation
gives an exact ordered total gap, so the general min/max argument applies. -/
theorem conservative_box_nonexpansive (step : (Cell → ℝ) → Cell → ℝ)
    {lower upper x y : Cell → ℝ}
    (monotone : MonotoneOn step (Icc lower upper))
    (conservative : ∀ stock ∈ Icc lower upper, (∑ i, step stock i) = ∑ i, stock i)
    (xBox : x ∈ Icc lower upper) (yBox : y ∈ Icc lower upper) :
    gap (step x) (step y) ≤ gap x y := by
  classical
  have inventory (a b : Cell → ℝ) (ha : a ∈ Icc lower upper) (hb : b ∈ Icc lower upper)
      (_ordered : a ≤ b) :
      weightedMass (fun _ => 1) (step b) - weightedMass (fun _ => 1) (step a) ≤
        weightedMass (fun _ => 1) b - weightedMass (fun _ => 1) a := by
    simp only [weightedMass, one_mul, conservative b hb, conservative a ha, le_refl]
  simpa only [gap, weightedGap, one_mul] using
    box_weighted_nonexpansive step (fun _ => 1) (fun _ => zero_le_one) monotone inventory xBox yBox

/-- Control a finite trajectory using exact local remainders and native
endpoint perturbations on the same openings. The input trajectories and
all local estimates are hypotheses. -/
theorem conservative_hold_prefix_error
    (ideal native : ℕ → Cell → ℝ) (step : ℕ → (Cell → ℝ) → Cell → ℝ)
    (duration : ℕ → ℝ) (n : ℕ) {lower upper : Cell → ℝ} {L M R H T : ℝ}
    (lipNonnegative : 0 ≤ L) (rateNonnegative : 0 ≤ M)
    (mesh : ∀ i < n, 0 ≤ duration i ∧ duration i ≤ H)
    (totalTime : (∑ i ∈ Finset.range n, duration i) = T)
    (monotone : ∀ i < n, MonotoneOn (step i) (Icc lower upper))
    (conservative : ∀ i < n, ∀ x ∈ Icc lower upper, (∑ j, step i x j) = ∑ j, x j)
    (idealBox : ∀ i < n, ideal i ∈ Icc lower upper)
    (nativeBox : ∀ i < n, native i ∈ Icc lower upper)
    (sameOpening : ∀ i < n, gap (ideal (i + 1)) (step i (ideal i)) ≤ L * M / 2 * duration i ^ 2)
    (perturbation : ∀ i < n, gap (step i (native i)) (native (i + 1)) ≤ R * duration i) :
    gap (ideal n) (native n) ≤ gap (ideal 0) (native 0) + T * (L * M * H / 2 + R) := by
  classical
  have accumulated := trace_gap (fun _ => (1 : ℝ)) ideal native step
    (fun i => L * M / 2 * duration i ^ 2) (fun i => R * duration i) n (fun _ => zero_le_one)
    (fun i hi => by
      simpa only [weightedGap, one_mul, gap] using
        conservative_box_nonexpansive (step i) (monotone i hi) (conservative i hi)
          (idealBox i hi) (nativeBox i hi))
    (fun i hi => by simpa only [weightedGap, one_mul, gap] using sameOpening i hi)
    (fun i hi => by simpa only [weightedGap, one_mul, gap] using perturbation i hi)
  have temporal := temporal_sum_le_max_step (fun i => L * M / 2 * duration i ^ 2) duration n
    (div_nonneg (mul_nonneg lipNonnegative rateNonnegative) (by norm_num)) mesh (fun _ _ => le_rfl)
  have nativeSum : (∑ i ∈ Finset.range n, R * duration i) = R * T := by
    rw [← Finset.mul_sum, totalTime]
  rw [totalTime] at temporal
  rw [Finset.sum_add_distrib, nativeSum] at accumulated
  calc
    _ ≤ gap (ideal 0) (native 0) +
        ((∑ i ∈ Finset.range n, L * M / 2 * duration i ^ 2) + R * T) := by
          simpa only [weightedGap, one_mul, gap] using accumulated
    _ ≤ gap (ideal 0) (native 0) + (L * M / 2 * H * T + R * T) :=
      add_le_add_left (add_le_add_right temporal _) _
    _ = _ := by ring

#print axioms paired_rate_sum_zero
#print axioms paired_hold_preserves_volume
#print axioms hold_step_monotoneOn
#print axioms conservative_box_nonexpansive
#print axioms conservative_hold_prefix_error

end GeoLean.Numerics.ConservativeHoldEulerError
