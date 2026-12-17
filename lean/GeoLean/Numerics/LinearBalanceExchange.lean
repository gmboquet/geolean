import Mathlib

/-!
# Exchange in a box constrained by one linear balance

After orienting each variable with a nonzero balance coefficient, its
contribution to the constraint is the coordinate itself. The objective
coefficient per unit balance is the original observable coefficient divided
by the balance coefficient. These lemmas describe the exchange, saturation
and optional-slack steps on the resulting allocation problem.
-/

namespace GeoLean.Numerics.LinearBalanceExchange

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Scaling a coordinate by a nonzero signed balance coefficient preserves
the interval when the scaled endpoints are ordered by minimum and maximum. -/
theorem oriented_interval {factor lo hi x : K} (nonzero : factor ≠ 0) (ordered : lo ≤ hi) :
    (lo ≤ x ∧ x ≤ hi) ↔
      min (factor * lo) (factor * hi) ≤ factor * x ∧
        factor * x ≤ max (factor * lo) (factor * hi) := by
  by_cases positive : 0 < factor
  · have endpoints := mul_le_mul_of_nonneg_left ordered positive.le
    rw [min_eq_left endpoints, max_eq_right endpoints]
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨mul_le_mul_of_nonneg_left hlo positive.le, mul_le_mul_of_nonneg_left hhi positive.le⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨le_of_mul_le_mul_left hlo positive, le_of_mul_le_mul_left hhi positive⟩
  · have negative : factor < 0 := lt_of_le_of_ne (le_of_not_gt positive) nonzero
    have endpoints := mul_le_mul_of_nonpos_left ordered negative.le
    rw [min_eq_right endpoints, max_eq_left endpoints]
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨mul_le_mul_of_nonpos_left hhi negative.le, mul_le_mul_of_nonpos_left hlo negative.le⟩
    · rintro ⟨hlo, hhi⟩
      have lower : (-factor) * lo ≤ (-factor) * x := by
        simpa only [neg_mul] using neg_le_neg hhi
      have upper : (-factor) * x ≤ (-factor) * hi := by
        simpa only [neg_mul] using neg_le_neg hlo
      exact ⟨le_of_mul_le_mul_left lower (neg_pos.mpr negative),
        le_of_mul_le_mul_left upper (neg_pos.mpr negative)⟩

/-- Every oriented value is obtained from a unique inverse scale on the
nonzero coefficient branch. This statement constructs the preimage. -/
theorem oriented_preimage {factor z : K} (nonzero : factor ≠ 0) :
    factor * (z / factor) = z := by
  rw [mul_comm, div_mul_cancel₀ _ nonzero]

/-- The objective contribution has the same value on the oriented axis. -/
theorem oriented_objective {weight factor x : K} (nonzero : factor ≠ 0) :
    (weight / factor) * (factor * x) = weight * x := by
  rw [← mul_assoc, div_mul_cancel₀ _ nonzero]

/-- An admissible exchange toward the higher slope retains feasibility
in both coordinates, preserves the balance, and increases the objective weakly. -/
theorem exchange_higher_slope {lowSlope highSlope low high capLow capHigh delta : K}
    (slopeOrder : lowSlope ≤ highSlope) (lowBounds : 0 ≤ low ∧ low ≤ capLow)
    (highBounds : 0 ≤ high ∧ high ≤ capHigh) (move : 0 ≤ delta)
    (available : delta ≤ low) (room : delta ≤ capHigh - high) :
    (0 ≤ low - delta ∧ low - delta ≤ capLow) ∧
      (0 ≤ high + delta ∧ high + delta ≤ capHigh) ∧
      (low - delta) + (high + delta) = low + high ∧
      lowSlope * low + highSlope * high ≤
        lowSlope * (low - delta) + highSlope * (high + delta) := by
  refine ⟨⟨by linarith [lowBounds.1], by linarith [lowBounds.2]⟩,
    ⟨by linarith [highBounds.1], by linarith [highBounds.2]⟩, by ring, ?_⟩
  calc
    lowSlope * low + highSlope * high ≤
        lowSlope * low + highSlope * high + (highSlope - lowSlope) * delta :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr slopeOrder) move)
    _ = lowSlope * (low - delta) + highSlope * (high + delta) := by ring

/-- The maximal allowed exchange reaches at least one coordinate endpoint. -/
theorem maximal_exchange_saturates {low high capHigh : K} :
    let delta := min low (capHigh - high)
    low - delta = 0 ∨ high + delta = capHigh := by
  dsimp
  by_cases enough : low ≤ capHigh - high
  · exact Or.inl (by rw [min_eq_left enough, sub_self])
  · exact Or.inr (by rw [min_eq_right (le_of_not_ge enough)]; ring)

/-- The remaining balance band and the coordinate capacity constrain a
single allocation. The offset is the sum of allocations left fixed. -/
def Allocation (offset lower upper capacity amount : K) : Prop :=
  0 ≤ amount ∧ amount ≤ capacity ∧ lower ≤ offset + amount ∧ offset + amount ≤ upper

/-- At a nonpositive slope, using only enough to meet the lower endpoint
remains feasible and loses no objective value. -/
theorem nonpositive_slope_at_required_amount {offset lower upper capacity amount slope : K}
    (valid : Allocation offset lower upper capacity amount) (sign : slope ≤ 0) :
    let required := max 0 (lower - offset)
    Allocation offset lower upper capacity required ∧ slope * amount ≤ slope * required := by
  dsimp
  rcases valid with ⟨nonnegative, within, lowerBound, upperBound⟩
  have sufficient : lower - offset ≤ amount := by linarith
  have minimal : max 0 (lower - offset) ≤ amount := max_le nonnegative sufficient
  have meetsFloor : lower ≤ offset + max 0 (lower - offset) := by
    have h := le_max_right (0 : K) (lower - offset)
    linarith
  exact ⟨⟨le_max_left _ _, le_trans minimal within, meetsFloor, by linarith⟩,
    mul_le_mul_of_nonpos_left minimal sign⟩

/-- At a nonnegative slope, the maximum allowed allocation remains
feasible and loses no objective value. -/
theorem nonnegative_slope_at_capacity {offset lower upper capacity amount slope : K}
    (valid : Allocation offset lower upper capacity amount) (sign : 0 ≤ slope) :
    let accepted := min capacity (upper - offset)
    Allocation offset lower upper capacity accepted ∧ slope * amount ≤ slope * accepted := by
  dsimp
  rcases valid with ⟨nonnegative, within, lowerBound, upperBound⟩
  have room : amount ≤ upper - offset := by linarith
  have maximal : amount ≤ min capacity (upper - offset) := le_min within room
  have meetsCeiling : offset + min capacity (upper - offset) ≤ upper := by
    have h := min_le_right capacity (upper - offset)
    linarith
  exact ⟨⟨le_trans nonnegative maximal, min_le_left _ _, by linarith, meetsCeiling⟩,
    mul_le_mul_of_nonneg_left maximal sign⟩

end GeoLean.Numerics.LinearBalanceExchange
