import Mathlib.Tactic

/-! Exact interval and prefix arguments for an oriented contiguous cut. -/
namespace GeoLean.Numerics.ConservativePathResidual

/-- Extending two adjoining cuts cancels the shared face before enclosure. -/
theorem adjoining_residuals_cancel (first second west shared east : ℝ) :
    (first + shared - west) + (second + east - shared) = first + second + east - west := by
  ring

/-- For a fixed right boundary the smallest eligible left-prefix score
maximizes the signed lower residual bound. -/
theorem smallest_left_score_maximizes
    {prefixRight eastLower chosenPrefix chosenWestUpper otherPrefix otherWestUpper : ℝ}
    (minimal : chosenPrefix + chosenWestUpper ≤ otherPrefix + otherWestUpper) :
    prefixRight - otherPrefix + eastLower - otherWestUpper ≤
      prefixRight - chosenPrefix + eastLower - chosenWestUpper := by
  linarith

theorem bounded_cut_residual {localSum west east localLower localUpper westLower westUpper eastLower eastUpper : ℝ}
    (sourceLo : localLower ≤ localSum) (sourceHi : localSum ≤ localUpper)
    (westLo : westLower ≤ west) (westHi : west ≤ westUpper)
    (eastLo : eastLower ≤ east) (eastHi : east ≤ eastUpper) :
    localLower + eastLower - westUpper ≤ localSum + east - west ∧
      localSum + east - west ≤ localUpper + eastUpper - westLower := by
  constructor <;> linarith

end GeoLean.Numerics.ConservativePathResidual
