import GeoLean.Validation.RegisteredCountBand

namespace RegisteredCountBandControls

open GeoLean.Validation.RegisteredCountBand

theorem interior_likelihood :
    bandMass 2 1 1 1 0 1 = 0 ∧ bandMass 2 1 1 1 1 1 = 1 / 2 ∧ bandMass 2 1 1 1 1 0 = 0 := by
  decide +kernel

theorem censored_zero_likelihood : bandMass 2 2 0 0 1 1 = 3 / 4 := by
  decide +kernel

theorem three_count_excluded (p : ℝ) (above : (normalizedDetection 1 3 : ℝ) ≤ p)
    (below : p ≤ (normalizedDetection 1 1 : ℝ)) : realBandMass 3 1 0 0 p < (7 : ℝ) / 16 := by
  have enclosure := (realBandMass_enclosed 3 1 0 0 1 3 1 1 p (by decide) (by decide) (by decide) above below).2
  have upper : (bandBounds 3 1 0 0 1 3 1 1).2 = (27 : ℚ) / 64 := by decide +kernel
  rw [upper] at enclosure
  exact enclosure.trans_lt (by norm_num)

#print axioms interior_likelihood
#print axioms censored_zero_likelihood
#print axioms three_count_excluded

end RegisteredCountBandControls
