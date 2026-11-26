import GeoLean.OneStrata.R01.IntervalReadout

namespace GeoLean.OneStrata.R01.IntervalReadout.Fixture

open GeoLean.OneStrata.R01.IntervalReadout

private def age (bin : Fin 4) : ℚ := 100 + 10 * (bin.val : ℚ)

private def weight (bin : Fin 4) : ℚ :=
  if bin.val = 1 ∨ bin.val = 2 then 2 / 5
  else if bin.val = 0 then 1 / 5
  else 0

private def scaledWeight (bin : Fin 4) : ℚ := weight bin / 2


private theorem rankedWeight : rankedBins weight = [1, 2, 0, 3] := by
  apply List.Perm.eq_of_sorted (le := precedes weight)
  · intro i j _ _ ij ji
    rcases ij with higher | ⟨equal, index⟩
    · rcases ji with lower | ⟨equal, _⟩
      · exact False.elim ((lt_asymm higher) lower)
      · exact False.elim ((ne_of_lt higher) equal)
    · rcases ji with higher | ⟨_, reverseIndex⟩
      · exact False.elim ((ne_of_lt higher) equal)
      · exact le_antisymm index reverseIndex
  · exact rankedBins_sorted weight
  · decide +kernel
  · apply (rankedBins_perm weight).trans
    have canonical : List.finRange 4 = [0, 1, 2, 3] := by decide +kernel
    rw [canonical]
    exact (List.Perm.swap 1 0 [2, 3]).trans ((List.Perm.swap 2 0 [3]).cons 1)

theorem equalWeightPrefersYounger :
    rankedSelection weight (2 / 5) = [1] ∧ rankedSelection weight (2 / 5) ≠ [2] := by
  unfold rankedSelection
  rw [rankedWeight]
  decide +kernel

theorem rankedBandRetainsNominalMass :
    let chosen := rankedSelection weight (4 / 5)
    chosen = [1, 2] ∧ rawBand age 112 chosen = ⟨110, 120⟩ ∧
      intervalMass age weight (rawBand age 112 chosen) = 4 / 5 := by
  unfold rankedSelection
  rw [rankedWeight]
  decide +kernel

theorem clippedBandCanFallBelowNominal :
    let original := rawBand age 112 (rankedSelection weight (4 / 5))
    let clipped := original.clip ⟨115, 120⟩
    clipped = ⟨115, 120⟩ ∧ intervalMass age weight clipped = 2 / 5 ∧
      intervalMass age weight clipped < (4 / 5) * totalMass weight := by
  unfold rankedSelection
  rw [rankedWeight]
  decide +kernel

theorem sectionWideningUsesEarlierLowAndLaterHigh :
    let raw : List AgeBand := [⟨100, 120⟩, ⟨110, 130⟩, ⟨90, 115⟩]
    sectionOrdered raw = false ∧
      widenSection raw = [⟨100, 130⟩, ⟨100, 130⟩, ⟨90, 115⟩] ∧
      sectionOrdered (widenSection raw) = true := by
  decide +kernel

theorem nonunitWeightsRequireNormalization :
    totalMass scaledWeight = 1 / 2 ∧ weightedAgeSum age scaledWeight = 56 ∧
      posteriorMean age scaledWeight = 112 ∧
      posteriorMean age scaledWeight ≠ weightedAgeSum age scaledWeight := by
  decide +kernel

theorem exactMeanEnclosureRetainsReportedError :
    |(11201 / 100 : ℚ) - posteriorMean age scaledWeight| ≤ 1 / 100 := by
  have enclosed : (56 : ℚ) / (1 / 2) ≤ posteriorMean age scaledWeight ∧
      posteriorMean age scaledWeight ≤ (56 : ℚ) / (1 / 2) :=
    posteriorMean_from_sum_bounds age scaledWeight (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact abs_error_from_enclosure enclosed (by decide +kernel) (by decide +kernel)

#print axioms equalWeightPrefersYounger
#print axioms rankedBandRetainsNominalMass
#print axioms clippedBandCanFallBelowNominal
#print axioms sectionWideningUsesEarlierLowAndLaterHigh
#print axioms nonunitWeightsRequireNormalization
#print axioms exactMeanEnclosureRetainsReportedError

end GeoLean.OneStrata.R01.IntervalReadout.Fixture
