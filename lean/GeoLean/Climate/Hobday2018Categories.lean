import GeoLean.Statistics.NormalizedDeparture

/-!
# Hobday et al. (2018), marine heatwave categories

DOI 10.5670/oceanog.2018.205, pp. 165–166, Figure 2 and Table 2.
Daily temperatures, means and percentile thresholds share units and a
fixed local climatological baseline. The overlap of the printed ranges
at exactly twice and three times the gap is exposed as a tie policy.
The text specifies a strict four-times cutoff for the extreme class.
-/

namespace GeoLean.Climate.Hobday2018Categories

open GeoLean.Statistics.NormalizedDeparture

inductive Category
  | moderate
  | strong
  | severe
  | extreme
  deriving DecidableEq

structure TiePolicy where
  promoteAtTwo : Bool
  promoteAtThree : Bool

noncomputable def dailyCategory (ties : TiePolicy) (severity : ℝ) : Option Category :=
  if severity ≤ 1 then none
  else if 4 < severity then some .extreme
  else if 3 < severity ∨ (severity = 3 ∧ ties.promoteAtThree) then some .severe
  else if 2 < severity ∨ (severity = 2 ∧ ties.promoteAtTwo) then some .strong
  else some .moderate

theorem day_below_or_at_threshold (ties : TiePolicy) (sample mean threshold : ℝ)
    (hgap : mean < threshold) :
    dailyCategory ties (departure sample mean threshold) = none ↔ sample ≤ threshold := by
  have hscale := multiple_lt_iff sample mean threshold 1 hgap
  have hkey : threshold < sample ↔ 1 < departure sample mean threshold := by
    rw [one_mul, add_sub_cancel] at hscale
    exact hscale
  rw [← not_lt, hkey, not_lt]
  unfold dailyCategory
  by_cases h : departure sample mean threshold ≤ 1
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    split
    · simp
    · split
      · simp
      · split <;> simp

/-- The original strict bands away from the two ambiguous ties, including
the printed strict extreme threshold at four. -/
theorem printed_category_bands (ties : TiePolicy) (s : ℝ) :
    (1 < s → s < 2 → dailyCategory ties s = some .moderate) ∧
    (2 < s → s < 3 → dailyCategory ties s = some .strong) ∧
    (3 < s → s ≤ 4 → dailyCategory ties s = some .severe) ∧
    (4 < s → dailyCategory ties s = some .extreme) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lo hi
    simp [dailyCategory, not_le.mpr lo, show ¬ (4 < s) by linarith,
      show ¬ (3 < s) by linarith, show s ≠ 3 by linarith,
      not_lt.mpr hi.le, ne_of_lt hi]
  · intro lo hi
    simp [dailyCategory, show ¬ (s ≤ 1) by linarith, show ¬ (4 < s) by linarith,
      not_lt.mpr hi.le, ne_of_lt hi, lo]
  · intro lo hi
    simp [dailyCategory, show ¬ (s ≤ 1) by linarith, not_lt.mpr hi, lo]
  · intro lo
    simp [dailyCategory, show ¬ (s ≤ 1) by linarith, lo]

theorem daily_category_affine_invariant (ties : TiePolicy)
    (sample mean threshold gain offset : ℝ) (hgain : gain ≠ 0) :
    dailyCategory ties (departure (gain * sample + offset)
      (gain * mean + offset) (gain * threshold + offset)) =
        dailyCategory ties (departure sample mean threshold) := by
  rw [departure_affine_invariant sample mean threshold gain offset hgain]

/-- The contemporaneous Python implementation floors
`1 + (T - threshold)/(threshold - mean)`. In exact arithmetic its
argument is the climatology-relative severity used in Figure 2. -/
theorem implementation_floor_argument (sample mean threshold : ℝ) (hgap : mean < threshold) :
    1 + (sample - threshold) / (threshold - mean) = departure sample mean threshold := by
  unfold departure
  field_simp [sub_ne_zero.mpr hgap.ne']
  ring

/-- An event day exactly at four times the gap meets the implementation's
inclusive Category IV test and the text's Category III band. -/
theorem four_times_boundary_discrepancy (ties : TiePolicy) :
    dailyCategory ties 4 = some .severe ∧
      (4 : ℤ) ≤ ⌊(4 : ℝ)⌋ := by
  constructor <;> norm_num [dailyCategory]

/-- The duration includes every gap day, even though it contributes to
none of the four categories in Table 2. -/
theorem table_two_duration_partition (days : List (Option Category)) :
    days.count none + days.count (some .moderate) + days.count (some .strong) +
      days.count (some .severe) + days.count (some .extreme) = days.length := by
  induction days with
  | nil => rfl
  | cons day rest ih =>
    cases day with
    | none => simp; omega
    | some category => cases category <;> simp <;> omega

private def roundsToPercent (duration count percent : Nat) : Bool :=
  decide (200 * count ≤ (2 * percent + 1) * duration ∧
    2 * percent * duration ≤ 200 * count + duration)

private def countWitness (duration : Nat) (percentages counts : List Nat) : Bool :=
  percentages.length == 4 && counts.length == 4 && decide (counts.sum ≤ duration) &&
    (counts.zip percentages).all (fun (count, percent) => roundsToPercent duration count percent)

/-- All ten rows admit integer category-day counts at the printed
rounding precision. The witnesses do not identify the original SST series. -/
theorem table_two_rounding_witnesses :
    countWitness 8 [100, 0, 0, 0] [8, 0, 0, 0] = true ∧
    countWitness 31 [58, 42, 0, 0] [18, 13, 0, 0] = true ∧
    countWitness 33 [76, 21, 0, 0] [25, 7, 0, 0] = true ∧
    countWitness 252 [59, 41, 0, 0] [148, 104, 0, 0] = true ∧
    countWitness 55 [55, 45, 0, 0] [30, 25, 0, 0] = true ∧
    countWitness 132 [86, 12, 2, 0] [114, 16, 2, 0] = true ∧
    countWitness 132 [76, 23, 2, 0] [100, 30, 2, 0] = true ∧
    countWitness 711 [44, 43, 13, 0] [313, 306, 92, 0] = true ∧
    countWitness 93 [44, 41, 13, 0] [41, 38, 12, 0] = true ∧
    countWitness 66 [42, 33, 12, 12] [28, 22, 8, 8] = true := by
  decide

#print axioms day_below_or_at_threshold
#print axioms printed_category_bands
#print axioms daily_category_affine_invariant
#print axioms implementation_floor_argument
#print axioms four_times_boundary_discrepancy
#print axioms table_two_duration_partition
#print axioms table_two_rounding_witnesses

end GeoLean.Climate.Hobday2018Categories
