import GeoLean.Numerics.SupportFrontTransfer
import Mathlib.Tactic

/-! Transport a conserved tail across an uncertain exposure clock.

The integrated weak balance is an explicit premise at each footprint
cut. Flux caps have to cover that same cut and its entire clock support.
The results transport an integrated observable without a pointwise
bound on depth or the speed of a discontinuity.
-/
namespace GeoLean.Numerics.ClockedTailFront

open MeasureTheory Set
open scoped BigOperators

/-- An absolute density cap bounds the total signed rate along a finite
boundary partition. Each measure is the length of a face piece, or the
area of a source piece, in the physical balance. -/
theorem abs_weighted_rate_le {ι : Type*} (pieces : Finset ι) (measure rate : ι → ℝ)
    {cap : ℝ} (measureNonnegative : ∀ i ∈ pieces, 0 ≤ measure i)
    (rateBound : ∀ i ∈ pieces, |rate i| ≤ cap) :
    |∑ i ∈ pieces, measure i * rate i| ≤ (∑ i ∈ pieces, measure i) * cap := by
  calc
    _ ≤ ∑ i ∈ pieces, |measure i * rate i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ pieces, measure i * cap := by
      apply Finset.sum_le_sum
      intro i member
      rw [abs_mul, abs_of_nonneg (measureNonnegative i member)]
      exact mul_le_mul_of_nonneg_left (rateBound i member) (measureNonnegative i member)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Cutting every cross-section against the same half-line cannot add
horizontal exposed boundary. Each ordered difference is clipped by
intersection with that half-line. -/
theorem clipped_horizontal_difference {α : Type*} (a b keep : Set α) :
    (a ∩ keep) \ (b ∩ keep) = (a \ b) ∩ keep := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_diff]
  tauto

/-- Clipping a row retains at most one run for each old run. Since a
nonempty retained run contributes two vertical edges, their count
does not exceed that of the original row. -/
theorem clipped_vertical_edge_count_le {ι : Type*} (runs : Finset ι) (active : ι → Prop)
    [DecidablePred active] : 2 * (runs.filter active).card ≤ 2 * runs.card := by
  have count := Finset.card_le_card (Finset.filter_subset active runs)
  omega

private theorem abs_net_rate_le
    {outwardX outwardY source exchange xCap yCap sourceCap exchangeCap : ℝ}
    (capX : |outwardX| ≤ xCap) (capY : |outwardY| ≤ yCap)
    (capS : |source| ≤ sourceCap) (capE : |exchange| ≤ exchangeCap) :
    |source + exchange - (outwardX + outwardY)| ≤ xCap + yCap + sourceCap + exchangeCap := by
  calc
    _ ≤ |source + exchange| + |outwardX + outwardY| := abs_sub _ _
    _ ≤ (sourceCap + exchangeCap) + (xCap + yCap) :=
      add_le_add ((abs_add_le _ _).trans (add_le_add capS capE))
        ((abs_add_le _ _).trans (add_le_add capX capY))
    _ = _ := by ring

/-- A signed weak balance gives an inventory bound in either time
direction. The directional caps can be products of exposed lengths
and independently bounded flux densities. The distributed source and
lumped exchange each require their own gross cap. -/
theorem abs_tail_change_le_rate_cap {a b : ℝ}
    (inventory outwardX outwardY source exchange : ℝ → ℝ) {xCap yCap sourceCap exchangeCap : ℝ}
    (balance : inventory b - inventory a =
      ∫ t in a..b, source t + exchange t - (outwardX t + outwardY t))
    (caps : ∀ t ∈ uIoc a b, |outwardX t| ≤ xCap ∧ |outwardY t| ≤ yCap ∧
      |source t| ≤ sourceCap ∧ |exchange t| ≤ exchangeCap) :
    |inventory b - inventory a| ≤ (xCap + yCap + sourceCap + exchangeCap) * |b - a| := by
  rw [balance]
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t => source t + exchange t - (outwardX t + outwardY t))
      (fun t ht => by
        rw [Real.norm_eq_abs]
        obtain ⟨capX, capY, capS, capE⟩ := caps t ht
        exact abs_net_rate_le capX capY capS capE))

/-- Time-varying rate caps give an integrated allowance over separate
authenticated time supports. Take the endpoints in chronological order. -/
theorem abs_tail_change_le_integrated_caps {a b : ℝ} (ordered : a ≤ b)
    (inventory outwardX outwardY source exchange xCap yCap sourceCap exchangeCap : ℝ → ℝ)
    (netIntegrable : IntervalIntegrable
      (fun t => source t + exchange t - (outwardX t + outwardY t)) volume a b)
    (capIntegrable : IntervalIntegrable (fun t => xCap t + yCap t + sourceCap t + exchangeCap t) volume a b)
    (balance : inventory b - inventory a =
      ∫ t in a..b, source t + exchange t - (outwardX t + outwardY t))
    (caps : ∀ t ∈ Icc a b, |outwardX t| ≤ xCap t ∧ |outwardY t| ≤ yCap t ∧
      |source t| ≤ sourceCap t ∧ |exchange t| ≤ exchangeCap t) :
    |inventory b - inventory a| ≤ ∫ t in a..b, xCap t + yCap t + sourceCap t + exchangeCap t := by
  rw [balance]
  refine (intervalIntegral.abs_integral_le_integral_abs ordered).trans ?_
  apply intervalIntegral.integral_mono_on ordered netIntegrable.abs capIntegrable
  intro t ht
  obtain ⟨capX, capY, capS, capE⟩ := caps t ht
  exact abs_net_rate_le capX capY capS capE

/-- The clock radius converts the capped rate into a volume allowance. -/
theorem tail_change_le_clock_allowance {target observed elapsed radius cap : ℝ}
    (transport : |observed - target| ≤ cap * elapsed) (clock : elapsed ≤ radius)
    (capNonnegative : 0 ≤ cap) :
    |observed - target| ≤ cap * radius :=
  transport.trans (mul_le_mul_of_nonneg_left clock capNonnegative)

/-- A finite sequence of admitted supports accumulates absolute
increment caps without replacing the physical signed balances. -/
theorem abs_tail_partition_increment_le (steps : ℕ) (inventory budget : ℕ → ℝ)
    (incrementBound : ∀ i ∈ Finset.range steps, |inventory (i + 1) - inventory i| ≤ budget i) :
    |inventory steps - inventory 0| ≤ ∑ i ∈ Finset.range steps, budget i := by
  rw [← Finset.sum_range_sub inventory steps]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum incrementBound)

/-- On a chronological partition, independent rate caps apply for
exactly their own support durations. -/
theorem abs_tail_partition_rate_cap (steps : ℕ) (inventory time cap : ℕ → ℝ)
    (ordered : ∀ i ∈ Finset.range steps, time i ≤ time (i + 1))
    (localBound : ∀ i ∈ Finset.range steps, |inventory (i + 1) - inventory i| ≤
      cap i * |time (i + 1) - time i|) :
    |inventory steps - inventory 0| ≤ ∑ i ∈ Finset.range steps, cap i * (time (i + 1) - time i) := by
  refine abs_tail_partition_increment_le steps inventory (fun i => cap i * (time (i + 1) - time i)) ?_
  intro i member
  simpa only [abs_of_nonneg (sub_nonneg.mpr (ordered i member))] using localBound i member

/-- If the uncertainty interval crosses the nominal clock, its earlier
and later supports give separate allowances. Their maximum covers the
two possible time directions. -/
theorem tail_allowance_from_clock_sides {observedTime nominalTime observed nominal before after : ℝ}
    (earlier : observedTime ≤ nominalTime → |observed - nominal| ≤ before)
    (later : nominalTime ≤ observedTime → |observed - nominal| ≤ after) :
    |observed - nominal| ≤ max before after := by
  rcases le_total observedTime nominalTime with early | late
  · exact (earlier early).trans (le_max_left _ _)
  · exact (later late).trans (le_max_right _ _)

/-- Transporting tails to the nominal time shifts a snapshot lower
profile down and its upper profile up by the same mass allowance. -/
theorem tail_sandwich_at_target_time {domain : Set ℝ} {lower upper snapshot target : ℝ → ℝ}
    {allowance : ℝ} (frame : ∀ x ∈ domain, lower x ≤ snapshot x ∧ snapshot x ≤ upper x)
    (transport : ∀ x ∈ domain, |snapshot x - target x| ≤ allowance) :
    ∀ x ∈ domain, lower x - allowance ≤ target x ∧ target x ≤ upper x + allowance := by
  intro x member
  obtain ⟨frameLo, frameHi⟩ := frame x member
  obtain ⟨shiftLo, shiftHi⟩ := abs_le.mp (transport x member)
  constructor <;> linarith only [frameLo, frameHi, shiftLo, shiftHi]

/-- The lower tail inverted at the increased threshold gives a left
bound, including on a plateau or a dry gap. -/
theorem first_sublevel_clock_lower {domain : Set ℝ} {lower target : ℝ → ℝ}
    {allowance level firstLower firstTarget : ℝ}
    (enclosed : ∀ x ∈ domain, lower x - allowance ≤ target x)
    (lowerLeast : IsLeast { x ∈ domain | lower x ≤ level + allowance } firstLower)
    (targetLeast : IsLeast { x ∈ domain | target x ≤ level } firstTarget) :
    firstLower ≤ firstTarget := by
  have shifted : IsLeast { x ∈ domain | lower x - allowance ≤ level } firstLower := by
    simpa only [sub_le_iff_le_add] using lowerLeast
  exact SupportFrontTransfer.first_sublevel_mono_tail enclosed shifted targetLeast

/-- The upper tail inverted at the reduced threshold gives a right
bound when a certified first cut of that upper tail is available. -/
theorem first_sublevel_clock_upper {domain : Set ℝ} {upper target : ℝ → ℝ}
    {allowance level firstUpper firstTarget : ℝ}
    (enclosed : ∀ x ∈ domain, target x ≤ upper x + allowance)
    (upperLeast : IsLeast { x ∈ domain | upper x ≤ level - allowance } firstUpper)
    (targetLeast : IsLeast { x ∈ domain | target x ≤ level } firstTarget) :
    firstTarget ≤ firstUpper := by
  have shifted : IsLeast { x ∈ domain | upper x + allowance ≤ level } firstUpper := by
    simpa only [le_sub_iff_add_le] using upperLeast
  exact SupportFrontTransfer.first_sublevel_mono_tail enclosed targetLeast shifted

/-- A negative reduced threshold need not have a certified inverse.
The full east endpoint follows from domain membership. -/
theorem first_sublevel_clock_full_upper {left right level firstTarget : ℝ}
    {target : ℝ → ℝ}
    (targetLeast : IsLeast { x ∈ Icc left right | target x ≤ level } firstTarget) :
    firstTarget ≤ right :=
  targetLeast.1.1.2

#print axioms abs_weighted_rate_le
#print axioms clipped_horizontal_difference
#print axioms clipped_vertical_edge_count_le
#print axioms abs_tail_change_le_rate_cap
#print axioms abs_tail_change_le_integrated_caps
#print axioms tail_change_le_clock_allowance
#print axioms abs_tail_partition_increment_le
#print axioms abs_tail_partition_rate_cap
#print axioms tail_allowance_from_clock_sides
#print axioms tail_sandwich_at_target_time
#print axioms first_sublevel_clock_lower
#print axioms first_sublevel_clock_upper
#print axioms first_sublevel_clock_full_upper

end GeoLean.Numerics.ClockedTailFront
