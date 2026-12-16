import GeoLean.Numerics.LipschitzPointPassage

/-!
# Endpoint-tightening recurrences for point-band passage

The forward sweep carries all previous samples to the next sample time.
The backward sweep adds all remaining constraints to each forward prefix.
Together the two recurrence equations and a last-sample base justify the
tightened values used by a scan, provided its input labels are sorted.
-/

namespace GeoLean.Numerics.LipschitzPointPassage

variable {ι : Type*}

theorem prefixEnvelope_advance {past : Finset ι} (present : past.Nonempty)
    (time lower upper : ι → ℝ) (rate : ℝ≥0) {previousTime nextTime : ℝ}
    (ordered : previousTime ≤ nextTime) (pastOnly : ∀ k ∈ past, time k ≤ previousTime) :
    lowerEnvelope past present time lower rate nextTime =
      lowerEnvelope past present time lower rate previousTime - (rate : ℝ) * (nextTime - previousTime) ∧
    upperEnvelope past present time upper rate nextTime =
      upperEnvelope past present time upper rate previousTime + (rate : ℝ) * (nextTime - previousTime) := by
  unfold lowerEnvelope upperEnvelope
  constructor
  · apply le_antisymm
    · apply Finset.sup'_le present _
      intro k hk
      have prev := Finset.le_sup' (fun q => lower q - (rate : ℝ) * |previousTime - time q|) hk
      rw [abs_of_nonneg (sub_nonneg.mpr (pastOnly k hk))] at prev
      rw [abs_of_nonneg (sub_nonneg.mpr ((pastOnly k hk).trans ordered))]
      nlinarith only [prev]
    · obtain ⟨k, hk, prev⟩ := Finset.exists_mem_eq_sup' present
        (fun q => lower q - (rate : ℝ) * |previousTime - time q|)
      rw [prev, abs_of_nonneg (sub_nonneg.mpr (pastOnly k hk))]
      have next := Finset.le_sup' (fun q => lower q - (rate : ℝ) * |nextTime - time q|) hk
      rw [abs_of_nonneg (sub_nonneg.mpr ((pastOnly k hk).trans ordered))] at next
      nlinarith only [next]
  · apply le_antisymm
    · obtain ⟨k, hk, prev⟩ := Finset.exists_mem_eq_inf' present
        (fun q => upper q + (rate : ℝ) * |previousTime - time q|)
      rw [prev, abs_of_nonneg (sub_nonneg.mpr (pastOnly k hk))]
      have next := Finset.inf'_le (fun q => upper q + (rate : ℝ) * |nextTime - time q|) hk
      rw [abs_of_nonneg (sub_nonneg.mpr ((pastOnly k hk).trans ordered))] at next
      nlinarith only [next]
    · apply Finset.le_inf' present _
      intro k hk
      have prev := Finset.inf'_le (fun q => upper q + (rate : ℝ) * |previousTime - time q|) hk
      rw [abs_of_nonneg (sub_nonneg.mpr (pastOnly k hk))] at prev
      rw [abs_of_nonneg (sub_nonneg.mpr ((pastOnly k hk).trans ordered))]
      nlinarith only [prev]

/-- Start the forward pass with the supplied band's exact endpoints. -/
theorem forwardTighten_initial (time lower upper : ι → ℝ) (rate : ℝ≥0) (anchor : ι) :
    lowerEnvelope {anchor} (Finset.singleton_nonempty _) time lower rate (time anchor) = lower anchor ∧
    upperEnvelope {anchor} (Finset.singleton_nonempty _) time upper rate (time anchor) = upper anchor := by
  constructor <;>
    simp only [lowerEnvelope, upperEnvelope, Finset.sup'_singleton, Finset.inf'_singleton,
      sub_self, abs_zero, mul_zero, sub_zero, add_zero]

/-- Append the new point after advancing the old prefix cones to its time. -/
theorem forwardTighten [DecidableEq ι] {past : Finset ι} (present : past.Nonempty)
    (time lower upper : ι → ℝ) (rate : ℝ≥0) {previousTime : ℝ} {next : ι}
    (ordered : previousTime ≤ time next) (pastOnly : ∀ k ∈ past, time k ≤ previousTime) :
    lowerEnvelope (insert next past) (Finset.insert_nonempty _ _) time lower rate (time next) =
      max (lower next) (lowerEnvelope past present time lower rate previousTime - (rate : ℝ) * (time next - previousTime)) ∧
    upperEnvelope (insert next past) (Finset.insert_nonempty _ _) time upper rate (time next) =
      min (upper next) (upperEnvelope past present time upper rate previousTime + (rate : ℝ) * (time next - previousTime)) := by
  have advance := prefixEnvelope_advance present time lower upper rate ordered pastOnly
  have lo : lowerEnvelope (insert next past) (Finset.insert_nonempty _ _) time lower rate (time next) =
      max (lower next) (lowerEnvelope past present time lower rate (time next)) := by
    simp only [lowerEnvelope, Finset.sup'_insert present, sub_self, abs_zero, mul_zero, sub_zero] <;>
      exact le_antisymm (sup_le (le_max_left _ _) (le_max_right _ _)) (max_le le_sup_left le_sup_right)
  have hi : upperEnvelope (insert next past) (Finset.insert_nonempty _ _) time upper rate (time next) =
      min (upper next) (upperEnvelope past present time upper rate (time next)) := by
    simp only [upperEnvelope, Finset.inf'_insert present, sub_self, abs_zero, mul_zero, add_zero] <;>
      exact le_antisymm (le_min inf_le_left inf_le_right) (le_inf (min_le_left _ _) (min_le_right _ _))
  exact ⟨lo.trans (congrArg (max (lower next)) advance.1), hi.trans (congrArg (min (upper next)) advance.2)⟩

/-- At the preceding label a forward prefix and the corrected next sample
suffice. Every unvisited original anchor starts at or after the next label. -/
theorem backwardTighten {samples past : Finset ι}
    (present : samples.Nonempty) (hasPast : past.Nonempty) (included : past ⊆ samples)
    (time lower upper : ι → ℝ) (rate : ℝ≥0) {left right : ℝ} (ordered : left ≤ right)
    (split : ∀ k ∈ samples, k ∈ past ∨ right ≤ time k) :
    lowerEnvelope samples present time lower rate left =
      max (lowerEnvelope past hasPast time lower rate left)
        (lowerEnvelope samples present time lower rate right - (rate : ℝ) * (right - left)) ∧
    upperEnvelope samples present time upper rate left =
      min (upperEnvelope past hasPast time upper rate left)
        (upperEnvelope samples present time upper rate right + (rate : ℝ) * (right - left)) := by
  let a := lowerEnvelope samples present time lower rate
  let b := upperEnvelope samples present time upper rate
  have distLower : |a right - a left| ≤ (rate : ℝ) * (right - left) := by
    simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ordered), a] using
      (lowerEnvelopeLipschitz samples present time lower rate).dist_le_mul right left
  have distUpper : |b left - b right| ≤ (rate : ℝ) * (right - left) := by
    simpa only [Real.dist_eq, abs_sub_comm left right, abs_of_nonneg (sub_nonneg.mpr ordered), b] using
      (upperEnvelopeLipschitz samples present time upper rate).dist_le_mul left right
  have lowTravel : a right - (rate : ℝ) * (right - left) ≤ a left := by
    linarith only [(abs_le.mp distLower).2]
  have highTravel : b left ≤ b right + (rate : ℝ) * (right - left) := by
    linarith only [(abs_le.mp distUpper).2]
  constructor
  · apply le_antisymm
    · unfold lowerEnvelope
      apply Finset.sup'_le present _
      intro k hk
      rcases split k hk with earlier | later
      · exact (Finset.le_sup' (fun q => lower q - (rate : ℝ) * |left - time q|) earlier).trans (le_max_left _ _)
      · have atRight := Finset.le_sup' (fun q => lower q - (rate : ℝ) * |right - time q|) hk
        rw [abs_of_nonpos (sub_nonpos.mpr later), neg_sub] at atRight
        apply le_trans _ (le_max_right _ _)
        rw [abs_of_nonpos (sub_nonpos.mpr (ordered.trans later)), neg_sub]
        nlinarith only [atRight]
    · apply max_le _ lowTravel
      unfold lowerEnvelope
      exact Finset.sup'_le hasPast _ (fun k hk =>
        Finset.le_sup' (fun q => lower q - (rate : ℝ) * |left - time q|) (included hk))
  · apply le_antisymm
    · apply le_min _ highTravel
      unfold upperEnvelope
      exact Finset.le_inf' hasPast _ (fun k hk =>
        Finset.inf'_le (fun q => upper q + (rate : ℝ) * |left - time q|) (included hk))
    · unfold upperEnvelope
      apply Finset.le_inf' present _
      intro k hk
      rcases split k hk with earlier | later
      · exact (min_le_left _ _).trans (Finset.inf'_le (fun q => upper q + (rate : ℝ) * |left - time q|) earlier)
      · have atRight := Finset.inf'_le (fun q => upper q + (rate : ℝ) * |right - time q|) hk
        rw [abs_of_nonpos (sub_nonpos.mpr later), neg_sub] at atRight
        apply le_trans (min_le_right _ _) _
        rw [abs_of_nonpos (sub_nonpos.mpr (ordered.trans later)), neg_sub]
        nlinarith only [atRight]

/-- Checking all tightened bands at their own sample labels is equivalent
to existence of one compatible signal over the complete time span. -/
theorem endpoint_feasibility {samples : Finset ι} (present : samples.Nonempty)
    (time lower upper : ι → ℝ) (rate : ℝ≥0) :
    (∀ i ∈ samples, lowerEnvelope samples present time lower rate (time i) ≤
        upperEnvelope samples present time upper rate (time i)) ↔
    ∃ q, Compatible samples time lower upper rate q := by
  constructor
  · intro consistent
    apply (compatible_iff_pairwise_gaps present).mpr
    intro i hi j hj
    have lo : lower i ≤ lowerEnvelope samples present time lower rate (time i) := by
      simpa only [lowerEnvelope, sub_self, abs_zero, mul_zero, sub_zero] using
        Finset.le_sup' (fun k => lower k - (rate : ℝ) * |time i - time k|) hi
    have up : upperEnvelope samples present time upper rate (time i) ≤
        upper j + (rate : ℝ) * |time i - time j| :=
      Finset.inf'_le (fun k => upper k + (rate : ℝ) * |time i - time k|) hj
    exact lo.trans ((consistent i hi).trans up)
  · rintro ⟨q, hq⟩ i _
    have sandwiched := compatible_between_envelopes present hq (time i)
    exact sandwiched.1.trans sandwiched.2

end GeoLean.Numerics.LipschitzPointPassage
