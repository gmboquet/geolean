import GeoLean.Geochronology.IntervalReadout
import Mathlib.Data.Finset.Card

/-! Endpoint conventions and counts of distinct taxa in an age interval.
A taxon may contribute several overlapping occurrence ranges. -/

namespace GeoLean.Geochronology.Richness

open GeoLean.Geochronology.IntervalReadout (AgeBand)

abbrev halfOpenPresent (band : AgeBand) (age : ℚ) : Prop :=
  band.younger < age ∧ age ≤ band.older

abbrev closedPresent (band : AgeBand) (age : ℚ) : Prop :=
  band.younger ≤ age ∧ age ≤ band.older

/-- One range's contribution after accumulating an insertion at the first
bin strictly after the younger endpoint and a removal strictly after the
older endpoint. The grid used to place the events must increase in Ma. -/
def differenceContribution (band : AgeBand) (age : ℚ) : ℤ :=
  (if band.younger < age then 1 else 0) - (if band.older < age then 1 else 0)

theorem differenceContribution_eq_indicator (band : AgeBand) (age : ℚ)
    (ordered : band.younger ≤ band.older) :
    differenceContribution band age = if halfOpenPresent band age then 1 else 0 := by
  by_cases younger : band.younger < age
  · by_cases older : band.older < age
    · simp [differenceContribution, younger, older, not_le_of_gt older]
    · simp [differenceContribution, younger, older, le_of_not_gt older]
  · have older : ¬ band.older < age := fun h => younger (ordered.trans_lt h)
    simp [differenceContribution, younger, older]

theorem closed_singleton_and_half_open_empty (age : ℚ) :
    closedPresent ⟨age, age⟩ age ∧ ¬ halfOpenPresent ⟨age, age⟩ age := by
  simp

abbrev overlapsStage (band stage : AgeBand) : Prop :=
  band.younger ≤ stage.older ∧ stage.younger ≤ band.older

theorem overlapsStage_iff_common_age {band stage : AgeBand}
    (rangeOrdered : band.younger ≤ band.older) (stageOrdered : stage.younger ≤ stage.older) :
    overlapsStage band stage ↔ ∃ age, closedPresent band age ∧ closedPresent stage age := by
  constructor
  · intro overlap
    exact ⟨max band.younger stage.younger,
      ⟨le_max_left _ _, max_le rangeOrdered overlap.2⟩,
      ⟨le_max_right _ _, max_le overlap.1 stageOrdered⟩⟩
  · rintro ⟨_, range, stage⟩
    exact ⟨range.1.trans stage.2, stage.1.trans range.2⟩

variable {Taxon : Type*} [DecidableEq Taxon]

def stageTaxa (stage : AgeBand) (ranges : List (Taxon × AgeBand)) : Finset Taxon :=
  ((ranges.filter fun row => decide (overlapsStage row.2 stage)).map Prod.fst).toFinset

def stageRichness (stage : AgeBand) (ranges : List (Taxon × AgeBand)) : ℕ :=
  (stageTaxa stage ranges).card

theorem mem_stageTaxa (stage : AgeBand) (ranges : List (Taxon × AgeBand)) (taxon : Taxon) :
    taxon ∈ stageTaxa stage ranges ↔ ∃ band, (taxon, band) ∈ ranges ∧ overlapsStage band stage := by
  simp only [stageTaxa, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨name, band⟩, ⟨used, overlaps⟩, rfl⟩
    exact ⟨band, used, overlaps⟩
  · rintro ⟨band, used, overlaps⟩
    exact ⟨(taxon, band), ⟨used, overlaps⟩, rfl⟩

/-- A second overlapping range component for an already counted taxon
cannot increase its stage richness. -/
theorem stageRichness_same_taxon (stage band : AgeBand) {ranges : List (Taxon × AgeBand)}
    {taxon : Taxon} (counted : taxon ∈ stageTaxa stage ranges) :
    stageRichness stage ((taxon, band) :: ranges) = stageRichness stage ranges := by
  unfold stageRichness
  congr 1
  ext name
  rw [mem_stageTaxa, mem_stageTaxa]
  constructor
  · rintro ⟨range, row, overlaps⟩
    rcases List.mem_cons.mp row with eq | rest
    · cases eq
      exact (mem_stageTaxa stage ranges taxon).mp counted
    · exact ⟨range, rest, overlaps⟩
  · rintro ⟨range, row, overlaps⟩
    exact ⟨range, List.mem_cons_of_mem _ row, overlaps⟩

end GeoLean.Geochronology.Richness
