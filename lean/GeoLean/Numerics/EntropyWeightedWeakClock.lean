import GeoLean.Numerics.WaterTailModulus
import Mathlib.Tactic

/-!
# Time-integrated mass flux work from weighted convex entropy

An interior numerical face can have an unbounded instantaneous speed
near vacuum. Its contribution to a weak water balance can still be
controlled through the exact convex-mixture depth variance. The estimate
uses a separate clock integral of the native speed times squared
displacement, and a signed boundary and source exchange budget.
-/

namespace GeoLean.Numerics.EntropyWeightedWeakClock

open Filter
open scoped BigOperators Topology

/-- In the depth Jensen gap, discard pairs of face intermediate states.
Keep only the pairs between the retained opening state and an intermediate.
This remains valid through exact vacuum. -/
theorem weighted_jensen_opening_anchor {Face : Type*} (faces : Finset Face)
    (weight value : Face → ℝ) {retained opening mixed : ℝ}
    (nonnegative : ∀ f ∈ faces, 0 ≤ weight f)
    (sumOne : retained + ∑ f ∈ faces, weight f = 1)
    (mean : mixed = retained * opening + ∑ f ∈ faces, weight f * value f) :
    retained * (∑ f ∈ faces, weight f * (value f - opening) ^ 2) ≤
      retained * (opening - mixed) ^ 2 + ∑ f ∈ faces, weight f * (value f - mixed) ^ 2 := by
  let offset := mixed - opening
  have sumWeights : (∑ f ∈ faces, weight f) = 1 - retained := by linarith only [sumOne]
  have centered : (∑ f ∈ faces, weight f * (value f - opening)) = offset := by
    dsimp only [offset]
    rw [show (∑ f ∈ faces, weight f * (value f - opening)) =
        (∑ f ∈ faces, weight f * value f) - (∑ f ∈ faces, weight f) * opening by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul], sumWeights]
    nlinarith only [mean]
  have hsquare :
      (∑ f ∈ faces, weight f * (value f - opening)) ^ 2 ≤
        (∑ f ∈ faces, weight f) * ∑ f ∈ faces, weight f * (value f - opening) ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul faces nonnegative
    · intro f member
      exact mul_nonneg (nonnegative f member) (sq_nonneg _)
    · intro f _
      ring
  rw [centered, sumWeights] at hsquare
  have shifted :
      (∑ f ∈ faces, weight f * (value f - mixed) ^ 2) =
        (∑ f ∈ faces, weight f * (value f - opening) ^ 2) -
          2 * offset * (∑ f ∈ faces, weight f * (value f - opening)) +
          offset ^ 2 * (∑ f ∈ faces, weight f) := by
    calc
      _ = ∑ f ∈ faces, (weight f * (value f - opening) ^ 2 -
          (2 * offset) * (weight f * (value f - opening)) + offset ^ 2 * weight f) := by
        apply Finset.sum_congr rfl
        intro f _
        dsimp only [offset]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have variance :
      retained * (opening - mixed) ^ 2 + (∑ f ∈ faces, weight f * (value f - mixed) ^ 2) =
        (∑ f ∈ faces, weight f * (value f - opening) ^ 2) - offset ^ 2 := by
    rw [shifted, centered, sumWeights, show opening - mixed = -offset by dsimp only [offset]; ring]
    ring
  rw [variance]
  nlinarith only [hsquare]

/-- The hydrostatic pressure correction does not enter this identity.
The two depth intermediate updates use the original physical mass
fluxes and one common numerical water flux. -/
theorem signed_face_centered_defect
    {speed flux physicalLeft physicalRight changeLeft changeRight : ℝ}
    (leftBalance : speed * changeLeft = physicalLeft - flux)
    (rightBalance : speed * changeRight = flux - physicalRight) :
    2 * flux = physicalLeft + physicalRight - speed * (changeLeft - changeRight) := by
  rw [mul_sub, leftBalance, rightBalance]
  ring

/-- Gross oriented face work is bounded by the opening physical fluxes
and the two intermediate depth changes. The common nonnegative measure
can include duration, face length and distance between cell centres. -/
theorem flux_work_from_signed_sides_le
    {measure speed flux physicalLeft physicalRight changeLeft changeRight : ℝ}
    (measureNonnegative : 0 ≤ measure) (speedNonnegative : 0 ≤ speed)
    (leftBalance : speed * changeLeft = physicalLeft - flux)
    (rightBalance : speed * changeRight = flux - physicalRight) :
    measure * |flux| ≤ measure * (|physicalLeft| + |physicalRight|) / 2 +
      measure * speed * (|changeLeft| + |changeRight|) / 2 := by
  have split : flux = (physicalLeft + physicalRight) / 2 - speed * (changeLeft - changeRight) / 2 := by
    nlinarith only [signed_face_centered_defect leftBalance rightBalance]
  rw [split]
  have physical : |(physicalLeft + physicalRight) / 2| ≤ (|physicalLeft| + |physicalRight|) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have correction : |speed * (changeLeft - changeRight) / 2| ≤
      speed * (|changeLeft| + |changeRight|) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg speedNonnegative]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) speedNonnegative
  have estimate := (abs_sub ((physicalLeft + physicalRight) / 2)
      (speed * (changeLeft - changeRight) / 2)).trans (add_le_add physical correction)
  calc
    _ ≤ measure * ((|physicalLeft| + |physicalRight|) / 2 +
        speed * (|changeLeft| + |changeRight|) / 2) := mul_le_mul_of_nonneg_left estimate measureNonnegative
    _ = _ := by ring

/-- Weighted Cauchy--Schwarz over the face incidences in a physical clock
window. The measure can contain an exact overlap factor. The entropy bound
controls the anchored square; the second sum retains the actual speeds,
spatial displacements and strictly positive opening weights. -/
theorem weighted_diffusive_work_le {FaceUse : Type*} (uses : Finset FaceUse)
    (measure retention distance change : FaceUse → ℝ)
    {gravity dissipation : ℝ} (gravityPositive : 0 < gravity)
    (measureNonnegative : ∀ f ∈ uses, 0 ≤ measure f)
    (retentionPositive : ∀ f ∈ uses, 0 < retention f)
    (entropy : gravity / 2 * (∑ f ∈ uses, measure f * retention f * change f ^ 2) ≤ dissipation) :
    (∑ f ∈ uses, measure f * distance f * |change f|) / 2 ≤
      Real.sqrt (dissipation * (∑ f ∈ uses, measure f * distance f ^ 2 / retention f) / (2 * gravity)) := by
  let diss := ∑ f ∈ uses, measure f * retention f * change f ^ 2
  let moment := ∑ f ∈ uses, measure f * distance f ^ 2 / retention f
  let flux := ∑ f ∈ uses, measure f * distance f * |change f|
  have cauchy : flux ^ 2 ≤ diss * moment := by
    dsimp only [flux, diss, moment]
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul uses
    · intro f member
      exact mul_nonneg (mul_nonneg (measureNonnegative f member) (retentionPositive f member).le) (sq_nonneg _)
    · intro f member
      exact div_nonneg (mul_nonneg (measureNonnegative f member) (sq_nonneg _))
        (retentionPositive f member).le
    · intro f member
      rw [mul_pow, sq_abs]
      field_simp [(retentionPositive f member).ne'] <;> ring
  have momentNonnegative : 0 ≤ moment :=
    Finset.sum_nonneg (fun f member => div_nonneg (mul_nonneg (measureNonnegative f member) (sq_nonneg _))
      (retentionPositive f member).le)
  have dissBound : diss ≤ 2 * dissipation / gravity := by
    apply (le_div_iff₀ gravityPositive).2
    change gravity / 2 * diss ≤ dissipation at entropy
    nlinarith only [entropy]
  have result : (flux / 2) ^ 2 ≤ dissipation * moment / (2 * gravity) := by
    calc
      _ = flux ^ 2 / 4 := by ring
      _ ≤ (2 * dissipation / gravity * moment) / 4 :=
        div_le_div_of_nonneg_right
          (cauchy.trans (mul_le_mul_of_nonneg_right dissBound momentNonnegative)) (by norm_num)
      _ = _ := by field_simp [gravityPositive.ne'] <;> ring
  have root := Real.sqrt_le_sqrt result
  rw [Real.sqrt_sq_eq_abs] at root
  exact (le_abs_self _).trans root

/-- If the speed moment is rate-bounded, a bounded cumulative entropy
budget gives a square-root clock bound on diffusion work. A downstream
ramp then yields this sixth-root modulus for the sharp suffix. A
rate bound on entropy as well would yield the stronger cube-root
modulus. The statement leaves both uniform warrants to the application. -/
theorem temporal_modulus_with_bounded_dissipation
    {first last stripSquare lengthScale advectiveRate diffusionSquare exchangeRate duration : ℝ}
    (durationPositive : 0 < duration) (lengthPositive : 0 < lengthScale)
    (stripNonnegative : 0 ≤ stripSquare) (diffusionNonnegative : 0 ≤ diffusionSquare)
    (rampEstimate : ∀ radius > 0,
      |last - first| ≤ Real.sqrt (stripSquare * radius) +
        (advectiveRate * duration + Real.sqrt (diffusionSquare * duration)) / radius +
        exchangeRate * duration) :
    let root := duration ^ (1 / 6 : ℝ)
    |last - first| ≤ (Real.sqrt (stripSquare * lengthScale) +
      Real.sqrt diffusionSquare / lengthScale) * root +
      (advectiveRate / lengthScale) * root ^ 4 + exchangeRate * duration := by
  let root : ℝ := duration ^ (1 / 6 : ℝ)
  change |last - first| ≤ (Real.sqrt (stripSquare * lengthScale) +
    Real.sqrt diffusionSquare / lengthScale) * root +
    (advectiveRate / lengthScale) * root ^ 4 + exchangeRate * duration
  have rootPositive : 0 < root := Real.rpow_pos_of_pos durationPositive _
  have power : root ^ 6 = duration := by
    dsimp only [root]
    rw [← Real.rpow_mul_natCast durationPositive.le (1 / 6 : ℝ) 6]
    norm_num
  have radiusPositive : 0 < lengthScale * root ^ 2 := mul_pos lengthPositive (pow_pos rootPositive _)
  have strip : Real.sqrt (stripSquare * (lengthScale * root ^ 2)) =
      Real.sqrt (stripSquare * lengthScale) * root := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg stripNonnegative lengthPositive.le),
      Real.sqrt_sq rootPositive.le]
  have timeRoot : Real.sqrt duration = root ^ 3 := by
    rw [← power, show root ^ 6 = (root ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg rootPositive.le _)]
  have work : (advectiveRate * duration + Real.sqrt (diffusionSquare * duration)) / (lengthScale * root ^ 2) =
      (advectiveRate / lengthScale) * root ^ 4 + (Real.sqrt diffusionSquare / lengthScale) * root := by
    rw [Real.sqrt_mul diffusionNonnegative, timeRoot, ← power]
    field_simp [lengthPositive.ne', rootPositive.ne'] <;> ring
  calc
    _ ≤ Real.sqrt (stripSquare * (lengthScale * root ^ 2)) +
        (advectiveRate * duration + Real.sqrt (diffusionSquare * duration)) / (lengthScale * root ^ 2) +
        exchangeRate * duration := rampEstimate _ radiusPositive
    _ = _ := by rw [strip, work]; ring

/-- Exact entropy bookkeeping gives a cumulative gap bound on an issued
trajectory. The boundary term is signed inward entropy work, and is zero
for the complete reflecting domain. The nonnegative positive parts retain
any adverse face allowance and source or boundary work. -/
theorem cumulative_gap_le_positive_work (steps : ℕ)
    (energy face source boundary drag gap : ℕ → ℝ)
    (closingNonnegative : 0 ≤ energy steps)
    (dragNonpositive : ∀ k ∈ Finset.range steps, drag k ≤ 0)
    (balance : ∀ k ∈ Finset.range steps,
      energy (k + 1) - energy k = face k + source k + boundary k + drag k - gap k) :
    (∑ k ∈ Finset.range steps, gap k) ≤ energy 0 +
      ∑ k ∈ Finset.range steps, (max (face k) 0 + max (source k) 0 + max (boundary k) 0) := by
  have telescoped :
      energy steps - energy 0 =
        (∑ k ∈ Finset.range steps, (face k + source k + boundary k + drag k)) -
        (∑ k ∈ Finset.range steps, gap k) := by
    calc
      _ = ∑ k ∈ Finset.range steps, (energy (k + 1) - energy k) := (Finset.sum_range_sub energy steps).symm
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl balance
  have bounded : (∑ k ∈ Finset.range steps, (face k + source k + boundary k + drag k)) ≤
      ∑ k ∈ Finset.range steps, (max (face k) 0 + max (source k) 0 + max (boundary k) 0) := by
    refine Finset.sum_le_sum fun k member => ?_
    linarith only [le_max_left (face k) 0, le_max_left (source k) 0,
      le_max_left (boundary k) 0, dragNonpositive k member]
  linarith only [telescoped, bounded, closingNonnegative]

/-- One-sixth and two-thirds powers are continuous down to zero. This
supplies the common decaying clock function to the compactness theorem
in WaterTailModulus once the physical rate premises are warranted. -/
noncomputable def dissipationClockModulus (leading advective exchange duration : ℝ) : ℝ :=
  let root := duration ^ (1 / 6 : ℝ)
  leading * root + advective * root ^ 4 + exchange * duration

theorem dissipationClockModulus_tendsto_zero (leading advective exchange : ℝ) :
    Tendsto (dissipationClockModulus leading advective exchange) (𝓝 0) (𝓝 0) := by
  have rootContinuous : Continuous (fun t : ℝ => t ^ (1 / 6 : ℝ)) :=
    Real.continuous_rpow_const (by norm_num)
  have c : Continuous (dissipationClockModulus leading advective exchange) :=
    (((continuous_const (y := leading)).mul rootContinuous).add
      ((continuous_const (y := advective)).mul (rootContinuous.pow 4))).add
      ((continuous_const (y := exchange)).mul continuous_id)
  have zero : dissipationClockModulus leading advective exchange 0 = 0 := by
    simp [dissipationClockModulus]
  have h : Tendsto (dissipationClockModulus leading advective exchange)
      (𝓝 0) (𝓝 (dissipationClockModulus leading advective exchange 0)) := c.continuousAt
  rwa [zero] at h

end GeoLean.Numerics.EntropyWeightedWeakClock
