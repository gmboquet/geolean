import GeoLean.Dynamics.SignedLinearDiscrepancy
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Interval enclosure of a varying quantity from clocked acquisitions. -/

namespace GeoLean.Numerics.ClockedSampleEnclosure

/-- The greatest separation of two closed intervals is reached at opposite endpoints. -/
theorem abs_sub_le_opposite_endpoints {a b aLo aHi bLo bHi : ℝ}
    (left : aLo ≤ a ∧ a ≤ aHi) (right : bLo ≤ b ∧ b ≤ bHi) :
    |a - b| ≤ max |aLo - bHi| |aHi - bLo| := by
  have upper : a - b ≤ max |aLo - bHi| |aHi - bLo| :=
    (sub_le_sub left.2 right.1).trans ((le_abs_self _).trans (le_max_right _ _))
  have lower : b - a ≤ max |aLo - bHi| |aHi - bLo| := calc
    b - a ≤ bHi - aLo := sub_le_sub right.2 left.1
    _ ≤ |bHi - aLo| := le_abs_self _
    _ = |aLo - bHi| := abs_sub_comm _ _
    _ ≤ _ := le_max_left _ _
  exact abs_le.mpr ⟨by linarith only [lower], upper⟩

/-- A bound on the represented acquisition and the error in its time label
encloses the physical quantity throughout a known distance from that label. -/
theorem band_from_anchor
    {time label acquired value measured lower upper rate timeLimit clockError : ℝ}
    (nonnegative : 0 ≤ rate)
    (reading : lower ≤ measured ∧ measured ≤ upper)
    (slew : |value - measured| ≤ rate * |time - acquired|)
    (distance : |time - label| ≤ timeLimit)
    (clock : |label - acquired| ≤ clockError) :
    lower - rate * (timeLimit + clockError) ≤ value ∧
      value ≤ upper + rate * (timeLimit + clockError) := by
  have elapsed : |time - acquired| ≤ timeLimit + clockError :=
    (abs_sub_le time label acquired).trans (add_le_add distance clock)
  have delta := abs_le.mp (slew.trans (mul_le_mul_of_nonneg_left elapsed nonnegative))
  constructor
  · linarith only [reading.1, delta.1]
  · linarith only [reading.2, delta.2]

/-- The same value must lie in both independently translated bands.
The two limits can use the nearer and farther labelled anchors of a half interval. -/
theorem common_two_anchor_image
    {time value rate : ℝ} (nonnegative : 0 ≤ rate)
    {labelA acquiredA measuredA lowerA upperA limitA errorA : ℝ}
    {labelB acquiredB measuredB lowerB upperB limitB errorB : ℝ}
    (readingA : lowerA ≤ measuredA ∧ measuredA ≤ upperA)
    (readingB : lowerB ≤ measuredB ∧ measuredB ≤ upperB)
    (slewA : |value - measuredA| ≤ rate * |time - acquiredA|)
    (slewB : |value - measuredB| ≤ rate * |time - acquiredB|)
    (distanceA : |time - labelA| ≤ limitA)
    (distanceB : |time - labelB| ≤ limitB)
    (clockA : |labelA - acquiredA| ≤ errorA)
    (clockB : |labelB - acquiredB| ≤ errorB) :
    max (lowerA - rate * (limitA + errorA)) (lowerB - rate * (limitB + errorB)) ≤ value ∧
      value ≤ min (upperA + rate * (limitA + errorA)) (upperB + rate * (limitB + errorB)) := by
  have A := band_from_anchor nonnegative readingA slewA distanceA clockA
  have B := band_from_anchor nonnegative readingB slewB distanceB clockB
  exact ⟨max_le A.1 B.1, le_min A.2 B.2⟩

/-- Lower-to-upper interval gaps between two acquisitions cannot exceed
the admitted slew times their longest possible elapsed separation. -/
theorem admissible_anchor_gap
    {timeA timeB labelA labelB valueA valueB lowerA upperA lowerB upperB rate d errorA errorB : ℝ}
    (nonnegative : 0 ≤ rate)
    (clockA : |timeA - labelA| ≤ errorA)
    (clockB : |labelB - timeB| ≤ errorB)
    (separation : |labelA - labelB| ≤ d)
    (a : lowerA ≤ valueA ∧ valueA ≤ upperA)
    (b : lowerB ≤ valueB ∧ valueB ≤ upperB)
    (slew : |valueA - valueB| ≤ rate * |timeA - timeB|) :
    max (lowerA - upperB) (lowerB - upperA) ≤ rate * (d + errorA + errorB) := by
  have elapsed : |timeA - timeB| ≤ d + errorA + errorB := calc
    |timeA - timeB| ≤ |timeA - labelA| + |labelA - timeB| := abs_sub_le _ _ _
    _ ≤ |timeA - labelA| + (|labelA - labelB| + |labelB - timeB|) :=
      add_le_add_left (abs_sub_le _ _ _) _
    _ ≤ errorA + (d + errorB) := add_le_add clockA (add_le_add separation clockB)
    _ = d + errorA + errorB := by linarith
  have delta := abs_le.mp (slew.trans (mul_le_mul_of_nonneg_left elapsed nonnegative))
  exact max_le (by linarith only [a.1, b.2, delta.2]) (by linarith only [b.1, a.2, delta.1])

/-- Transport a measured value with a signed rate bound through uncertain
but positively ordered acquisition and observation clocks. -/
theorem forward_signed_drift_enclosure
    {acquired time acquisitionLo acquisitionHi queryLo queryHi measured value valueLo valueHi rateLo rateHi : ℝ}
    (acquisition : acquisitionLo ≤ acquired ∧ acquired ≤ acquisitionHi)
    (query : queryLo ≤ time ∧ time ≤ queryHi)
    (forward : acquisitionHi ≤ queryLo)
    (reading : valueLo ≤ measured ∧ measured ≤ valueHi)
    (lower : (time - acquired) * rateLo ≤ value - measured)
    (upper : value - measured ≤ (time - acquired) * rateHi) :
    valueLo + min ((queryLo - acquisitionHi) * rateLo) ((queryHi - acquisitionLo) * rateLo) ≤ value ∧
      value ≤ valueHi + max ((queryLo - acquisitionHi) * rateHi) ((queryHi - acquisitionLo) * rateHi) := by
  have bounds :
      (queryLo - acquisitionHi) ≤ time - acquired ∧ time - acquired ≤ (queryHi - acquisitionLo) :=
    ⟨sub_le_sub query.1 acquisition.2, sub_le_sub query.2 acquisition.1⟩
  have lo := (GeoLean.Dynamics.SignedLinearDiscrepancy.nonnegative_weight_product_bound
    (sub_nonneg.mpr forward) bounds.1 bounds.2 (le_refl rateLo) (le_refl rateLo)).1.trans lower
  have hi := upper.trans (GeoLean.Dynamics.SignedLinearDiscrepancy.nonnegative_weight_product_bound
    (sub_nonneg.mpr forward) bounds.1 bounds.2 (le_refl rateHi) (le_refl rateHi)).2
  constructor
  · linarith only [reading.1, lo]
  · linarith only [reading.2, hi]

end GeoLean.Numerics.ClockedSampleEnclosure
