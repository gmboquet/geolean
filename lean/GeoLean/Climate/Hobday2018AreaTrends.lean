import GeoLean.Climate.Hobday2018Categories
import GeoLean.Statistics.CenteredLinearTrend
import GeoLean.Statistics.WeightedCategoryArea

/-!
# Hobday et al. (2018), maximum annual category and ocean-area trend

Figure 5 gives one maximum category for each ocean cell in each year.
An event membership mask determines which days can contribute. The
finite area calculation assumes a common observed ocean domain and
nonnegative cell areas. The trend bound treats the times as exact.
-/

namespace GeoLean.Climate.Hobday2018AreaTrends

open GeoLean.Climate.Hobday2018Categories
open GeoLean.Statistics.CenteredLinearTrend
open GeoLean.Statistics.WeightedCategoryArea
open scoped BigOperators

def categoryLevel : Option Category → ℕ
  | none => 0
  | some .moderate => 1
  | some .strong => 2
  | some .severe => 3
  | some .extreme => 4

noncomputable def eventLevel (ties : TiePolicy) (insideEvent : Bool) (severity : ℝ) : ℕ :=
  if insideEvent then categoryLevel (dailyCategory ties severity) else 0

def annualLevel {Day : Type*} [Fintype Day] (daily : Day → ℕ) : ℕ :=
  Finset.univ.sup daily

theorem annual_level_reached_iff {Day : Type*} [Fintype Day] (daily : Day → ℕ)
    {level : ℕ} (hlevel : 0 < level) :
    level ≤ annualLevel daily ↔ ∃ day, level ≤ daily day := by
  simpa [annualLevel] using
    (Finset.le_sup_iff (s := (Finset.univ : Finset Day)) (f := daily) (a := level) hlevel)

theorem event_level_le_four (ties : TiePolicy) (insideEvent : Bool) (s : ℝ) :
    eventLevel ties insideEvent s ≤ 4 := by
  unfold eventLevel
  split
  · cases h : dailyCategory ties s with
    | none => simp [categoryLevel]
    | some category => cases category <;> decide
  · decide

theorem annual_level_le_four {Day : Type*} [Fintype Day] (ties : TiePolicy)
    (insideEvent : Day → Bool) (severity : Day → ℝ) :
    annualLevel (fun day => eventLevel ties (insideEvent day) (severity day)) ≤ 4 :=
  Finset.sup_le_iff.2 (fun day _ => event_level_le_four ties (insideEvent day) (severity day))

/-- The figure's five category areas partition the shared ocean domain.
A finite type for the five levels enforces that no other level occurs. -/
theorem figure_five_shares_sum_one {Cell : Type*} [Fintype Cell] (area : Cell → ℝ)
    (annual : Cell → Fin 5) (harea : (∑ i, area i) ≠ 0) :
    (∑ category : Fin 5, share area annual category) = 1 :=
  shares_sum_one area annual harea

/-- A bound on misclassified ocean area in each year gives a bound on
the change of the fitted annual trend for any one category. -/
theorem figure_five_trend_abs_sub_le {Year Cell : Type*} [Fintype Year] [Fintype Cell]
    (time : Year → ℝ) (area : Cell → ℝ) (annual reference : Year → Cell → Fin 5)
    (category : Fin 5) (first last : ℝ) {tolerance : ℝ}
    (htime : 0 < timeSquareSum time)
    (harea : ∀ i, 0 ≤ area i) (htotal : 0 < ∑ i, area i)
    (hmask : ∀ year,
      disagreementArea area (annual year) (reference year) / ∑ i, area i ≤ tolerance) :
    let actual := fun year => share area (annual year) category
    let comparison := fun year => share area (reference year) category
    |slope time actual * (last - first) - slope time comparison * (last - first)| ≤
      |last - first| * slopeError time tolerance := by
  apply period_change_abs_sub_le _ _ _ _ _ htime
  intro year
  exact (share_abs_sub_le area (annual year) (reference year) category harea htotal).trans (hmask year)

#print axioms annual_level_reached_iff
#print axioms event_level_le_four
#print axioms annual_level_le_four
#print axioms figure_five_shares_sum_one
#print axioms figure_five_trend_abs_sub_le

end GeoLean.Climate.Hobday2018AreaTrends
