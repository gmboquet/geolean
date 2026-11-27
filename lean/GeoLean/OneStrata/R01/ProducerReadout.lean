import GeoLean.OneStrata.R01.IntervalReadout

/-! Exact arithmetic specification of the supplied producer's hard-anchor
interval readout. A release trace must establish the selected bins and the
center actually used. Published interval order is a separate check. -/

namespace GeoLean.OneStrata.R01.ProducerReadout

open IntervalReadout
open scoped BigOperators

def clampAge (fixed : AgeBand) (age : ℚ) : ℚ :=
  max (min age fixed.older) fixed.younger

/-- The source clamps both endpoints, then includes the reported center. -/
def anchoredBand (raw fixed : AgeBand) (center : ℚ) : AgeBand :=
  ⟨min (clampAge fixed raw.younger) center, max (clampAge fixed raw.older) center⟩

theorem anchoredBand_contains_center (raw fixed : AgeBand) (center : ℚ) :
    (anchoredBand raw fixed center).Contains center :=
  ⟨min_le_right _ _, le_max_right _ _⟩

theorem clampAge_in_bounds {fixed : AgeBand} (ordered : fixed.younger ≤ fixed.older)
    (age : ℚ) : fixed.Contains (clampAge fixed age) :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) ordered⟩

theorem anchoredBand_inside_fixed {raw fixed : AgeBand} {center age : ℚ}
    (centerInBounds : fixed.Contains center) (kept : (anchoredBand raw fixed center).Contains age) :
    fixed.Contains age := by
  have ordered := centerInBounds.1.trans centerInBounds.2
  exact ⟨(le_min (clampAge_in_bounds ordered raw.younger).1 centerInBounds.1).trans kept.1,
    kept.2.trans (max_le (clampAge_in_bounds ordered raw.older).2 centerInBounds.2)⟩

theorem anchoredBand_contains_intersection {raw fixed : AgeBand} (center : ℚ) {age : ℚ}
    (inRaw : raw.Contains age) (inFixed : fixed.Contains age) :
    (anchoredBand raw fixed center).Contains age := by
  exact ⟨(min_le_left _ _).trans (max_le ((min_le_left _ _).trans inRaw.1) inFixed.1),
    (le_max_of_le_left (le_min inRaw.2 inFixed.2)).trans (le_max_left _ _)⟩

variable {bins : ℕ}

/-- We can certify retained posterior mass even when the producer's ordering
of equal-weight bins differs from the reference's tie rule. The witness is
the actual selected set and its mass, not a reconstructed ordering. -/
theorem anchoredBand_mass_of_selected (age weight : Fin bins → ℚ) (raw fixed : AgeBand)
    (center nominal : ℚ) (selected : Finset (Fin bins)) (positive : 0 < totalMass weight)
    (nonnegative : ∀ bin, 0 ≤ weight bin)
    (selectedMass : nominal * totalMass weight ≤ ∑ bin ∈ selected, weight bin)
    (encloses : ∀ bin ∈ selected, raw.Contains (age bin) ∧ fixed.Contains (age bin)) :
    nominal ≤ intervalMass age weight (anchoredBand raw fixed center) / totalMass weight := by
  apply (le_div_iff₀ positive).mpr
  exact selectedMass.trans (selected_mass_le age weight _ selected nonnegative
    (fun bin member => anchoredBand_contains_intersection center
      (encloses bin member).1 (encloses bin member).2))

/-- A hard-anchor band preserves nominal mass when it already contains all
positive posterior support. This premise must be checked on the same
marginal used at readout, including any anchor-conflict fallback. -/
theorem anchoredBand_mass_of_support (age weight : Fin bins → ℚ) (raw fixed : AgeBand)
    (center nominal : ℚ) (positive : 0 < totalMass weight)
    (nonnegative : ∀ bin, 0 ≤ weight bin)
    (supported : ∀ bin, 0 < weight bin → fixed.Contains (age bin))
    (rawMass : nominal ≤ intervalMass age weight raw / totalMass weight) :
    nominal ≤ intervalMass age weight (anchoredBand raw fixed center) / totalMass weight := by
  apply (le_div_iff₀ positive).mpr
  apply ((le_div_iff₀ positive).mp rawMass).trans
  simp only [intervalMass, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro bin _
  by_cases inRaw : raw.Contains (age bin)
  · by_cases w : 0 < weight bin
    · rw [if_pos inRaw, if_pos (anchoredBand_contains_intersection center inRaw (supported bin w))]
    · have zero := le_antisymm (le_of_not_gt w) (nonnegative bin)
      simp [zero]
  · by_cases kept : (anchoredBand raw fixed center).Contains (age bin)
    · rw [if_neg inRaw, if_pos kept]
      exact nonnegative bin
    · rw [if_neg inRaw, if_neg kept]

/-- If the center lies in the hard-anchor band, a deficient mass bound for
that band also bounds the producer's interval. -/
theorem anchoredBand_below_nominal (age weight : Fin bins → ℚ) (raw fixed : AgeBand)
    {center nominal : ℚ} (positive : 0 < totalMass weight)
    (nonnegative : ∀ bin, 0 ≤ weight bin) (centerInBounds : fixed.Contains center)
    (tooLittle : intervalMass age weight fixed / totalMass weight < nominal) :
    intervalMass age weight (anchoredBand raw fixed center) / totalMass weight < nominal :=
  lt_of_le_of_lt
    (div_le_div_of_nonneg_right
      (intervalMass_mono age weight _ fixed nonnegative
        (fun _ => anchoredBand_inside_fixed centerInBounds)) positive.le) tooLittle

end GeoLean.OneStrata.R01.ProducerReadout
