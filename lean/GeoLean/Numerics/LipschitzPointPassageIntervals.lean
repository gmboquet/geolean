import GeoLean.Numerics.LipschitzPointPassage
import Mathlib.Data.Rat.Cast.Order

/-!
# Gates for a clipped first-attainment interval

These interval identities apply over both the rationals and the reals. They
connect the arithmetic in one positive-slew scan segment with the hit sets of
the two-sided envelopes. Each statement uses a closed time and threshold
convention.
-/

namespace GeoLean.Numerics.LipschitzPointPassage

open Set

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def possibleEnter (left upperLeft rate level : K) : K :=
  max left (left + (level - upperLeft) / rate)

def possibleLeave (right upperRight rate level : K) : K :=
  min right (right - (level - upperRight) / rate)

def guaranteedEnter (left right lowerRight rate level : K) : K :=
  max left (right - (lowerRight - level) / rate)

/-- The permissive threshold set on a segment is the intersection of the
two upper-cone halfspaces with the closed time interval. -/
theorem upperCone_hit_iff_mem_clipped {left right upperLeft upperRight rate level t : K}
    (positive : 0 < rate) :
    (t ∈ Icc left right ∧
      level ≤ min (upperLeft + rate * (t - left)) (upperRight + rate * (right - t))) ↔
    t ∈ Icc (possibleEnter left upperLeft rate level) (possibleLeave right upperRight rate level) := by
  simp only [mem_Icc, le_min_iff, possibleEnter, possibleLeave, max_le_iff]
  constructor
  · rintro ⟨⟨start, stop⟩, rising, falling⟩
    have enter : (level - upperLeft) / rate ≤ t - left :=
      (div_le_iff₀ positive).mpr (by nlinarith only [rising])
    have leave : (level - upperRight) / rate ≤ right - t :=
      (div_le_iff₀ positive).mpr (by nlinarith only [falling])
    exact ⟨⟨start, by linarith only [enter]⟩, stop, by linarith only [leave]⟩
  · rintro ⟨⟨start, enter⟩, stop, leave⟩
    have rising := (div_le_iff₀ positive).mp
      (show (level - upperLeft) / rate ≤ t - left by linarith only [enter])
    have falling := (div_le_iff₀ positive).mp
      (show (level - upperRight) / rate ≤ right - t by linarith only [leave])
    exact ⟨⟨start, stop⟩, by nlinarith only [rising], by nlinarith only [falling]⟩

/-- If the left endpoint lower envelope is strictly below threshold, the
decreasing left cone stays below threshold throughout this segment. -/
theorem lowerCone_hit_iff_mem_clipped {left right lowerLeft lowerRight rate level t : K}
    (positive : 0 < rate) (leftLow : lowerLeft < level) :
    (t ∈ Icc left right ∧
      level ≤ max (lowerLeft - rate * (t - left)) (lowerRight - rate * (right - t))) ↔
    t ∈ Icc (guaranteedEnter left right lowerRight rate level) right := by
  simp only [mem_Icc, le_max_iff, guaranteedEnter, max_le_iff]
  constructor
  · rintro ⟨⟨start, stop⟩, hit⟩
    have hmul := mul_nonneg positive.le (sub_nonneg.mpr start)
    have rightHit : level ≤ lowerRight - rate * (right - t) :=
      hit.resolve_left (by linarith only [hmul, leftLow])
    have enter : right - t ≤ (lowerRight - level) / rate :=
      (le_div_iff₀ positive).mpr (by nlinarith only [rightHit])
    exact ⟨⟨start, by linarith only [enter]⟩, stop⟩
  · rintro ⟨⟨start, enter⟩, stop⟩
    have hit := (le_div_iff₀ positive).mp
      (show right - t ≤ (lowerRight - level) / rate by linarith only [enter])
    exact ⟨⟨start, stop⟩, Or.inr (by nlinarith only [hit])⟩

/-- No definite hit can occur in a segment whose two tightened lower
endpoints are strictly below threshold. -/
theorem lowerCone_lt_of_endpoints_lt {left right lowerLeft lowerRight rate level t : K}
    (rateNonnegative : 0 ≤ rate) (inside : t ∈ Icc left right)
    (lowLeft : lowerLeft < level) (lowRight : lowerRight < level) :
    max (lowerLeft - rate * (t - left)) (lowerRight - rate * (right - t)) < level := by
  have fromLeft := mul_nonneg rateNonnegative (sub_nonneg.mpr inside.1)
  have fromRight := mul_nonneg rateNonnegative (sub_nonneg.mpr inside.2)
  exact max_lt (by linarith only [fromLeft, lowLeft]) (by linarith only [fromRight, lowRight])

/-- Clipping at the left endpoint still leaves a nonempty interval if the
right tightened lower endpoint attains threshold. Equality at the right
endpoint is encompassed. -/
theorem guaranteedEnter_le_right {left right lowerRight rate level : K}
    (ordered : left ≤ right) (positive : 0 < rate) (rightHit : level ≤ lowerRight) :
    guaranteedEnter left right lowerRight rate level ≤ right := by
  exact max_le ordered (sub_le_self _ (div_nonneg (sub_nonneg.mpr rightHit) positive.le))

end Field

theorem rational_clips_cast (left right upperLeft upperRight lowerRight rate level : ℚ) :
    ((possibleEnter left upperLeft rate level : ℚ) : ℝ) =
      possibleEnter (left : ℝ) upperLeft rate level ∧
    ((possibleLeave right upperRight rate level : ℚ) : ℝ) =
      possibleLeave (right : ℝ) upperRight rate level ∧
    ((guaranteedEnter left right lowerRight rate level : ℚ) : ℝ) =
      guaranteedEnter (left : ℝ) right lowerRight rate level := by
  simp [possibleEnter, possibleLeave, guaranteedEnter, Rat.cast_max, Rat.cast_min, Rat.cast_div]

/-- The local clipped permissive interval is exactly the global envelope's
hit set restricted to any span without an intervening sample. -/
theorem upperEnvelope_hit_iff_mem_clipped {ι : Type*} {samples : Finset ι} (present : samples.Nonempty)
    (time lower upper : ι → ℝ) (rate : ℝ≥0) (positive : 0 < (rate : ℝ)) {i j : ι}
    (adjacent : ∀ k ∈ samples, time k ≤ time i ∨ time j ≤ time k) {t level : ℝ} :
    let hi := upperEnvelope samples present time upper rate
    (t ∈ Icc (time i) (time j) ∧ level ≤ hi t) ↔
      t ∈ Icc (possibleEnter (time i) (hi (time i)) rate level)
        (possibleLeave (time j) (hi (time j)) rate level) := by
  let hi := upperEnvelope samples present time upper rate
  change (t ∈ Icc (time i) (time j) ∧ level ≤ hi t) ↔
    t ∈ Icc (possibleEnter (time i) (hi (time i)) rate level)
      (possibleLeave (time j) (hi (time j)) rate level)
  let left := time i
  let right := time j
  have clips := upperCone_hit_iff_mem_clipped (left := left) (right := right)
    (upperLeft := hi left) (upperRight := hi right) (t := t) (level := level) positive
  constructor
  · rintro ⟨inside, hit⟩
    have endpoints := (adjacent_tightened_cones present time lower upper rate inside adjacent).2
    exact clips.mp ⟨inside, endpoints ▸ hit⟩
  · intro h
    obtain ⟨inside, hit⟩ := clips.mpr h
    have endpoints := (adjacent_tightened_cones present time lower upper rate inside adjacent).2
    exact ⟨inside, endpoints.symm ▸ hit⟩

/-- A span starting below the definite threshold can attain it only through
the approaching right cone. Its clipped range agrees with the global lower
envelope whenever the span has no intervening sample. -/
theorem lowerEnvelope_hit_iff_mem_clipped {ι : Type*} {samples : Finset ι} (present : samples.Nonempty)
    (time lower upper : ι → ℝ) (rate : ℝ≥0) (positive : 0 < (rate : ℝ)) {i j : ι}
    (adjacent : ∀ k ∈ samples, time k ≤ time i ∨ time j ≤ time k) {t level : ℝ}
    (startLow : lowerEnvelope samples present time lower rate (time i) < level) :
    let lo := lowerEnvelope samples present time lower rate
    (t ∈ Icc (time i) (time j) ∧ level ≤ lo t) ↔
      t ∈ Icc (guaranteedEnter (time i) (time j) (lo (time j)) rate level) (time j) := by
  let lo := lowerEnvelope samples present time lower rate
  change (t ∈ Icc (time i) (time j) ∧ level ≤ lo t) ↔
    t ∈ Icc (guaranteedEnter (time i) (time j) (lo (time j)) rate level) (time j)
  have clips := lowerCone_hit_iff_mem_clipped (left := time i) (right := time j)
    (lowerLeft := lo (time i)) (lowerRight := lo (time j)) (t := t) positive startLow
  constructor
  · rintro ⟨inside, hit⟩
    have endpoints := (adjacent_tightened_cones present time lower upper rate inside adjacent).1
    exact clips.mp ⟨inside, endpoints ▸ hit⟩
  · intro h
    obtain ⟨inside, hit⟩ := clips.mpr h
    have endpoints := (adjacent_tightened_cones present time lower upper rate inside adjacent).1
    exact ⟨inside, endpoints.symm ▸ hit⟩

end GeoLean.Numerics.LipschitzPointPassage
