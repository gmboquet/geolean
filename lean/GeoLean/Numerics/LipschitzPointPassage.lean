import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# First threshold attainment from compatible point bands

Clock-normalized point bands and a uniform Lipschitz bound describe one class
of real signals. The finite lower and upper envelopes lie in that class if it
is nonempty. Thus extrema are realized by whole compatible signals, even
when no monotonicity or guaranteed positive crossing slope is available.
-/

namespace GeoLean.Numerics.LipschitzPointPassage

open Set
open scoped NNReal

noncomputable section

variable {ι : Type*}

def lowerEnvelope (samples : Finset ι) (present : samples.Nonempty)
    (time lower : ι → ℝ) (rate : ℝ≥0) (t : ℝ) : ℝ :=
  samples.sup' present (fun i => lower i - (rate : ℝ) * |t - time i|)

def upperEnvelope (samples : Finset ι) (present : samples.Nonempty)
    (time upper : ι → ℝ) (rate : ℝ≥0) (t : ℝ) : ℝ :=
  samples.inf' present (fun i => upper i + (rate : ℝ) * |t - time i|)

/-- A pair of supplied bands cannot be separated by more than the slew times
their time separation. Using all ordered pairs includes both directions. -/
def PairwiseGaps (samples : Finset ι) (time lower upper : ι → ℝ) (rate : ℝ≥0) : Prop :=
  ∀ i ∈ samples, ∀ j ∈ samples, lower i ≤ upper j + (rate : ℝ) * |time i - time j|

def Compatible (samples : Finset ι) (time lower upper : ι → ℝ) (rate : ℝ≥0)
    (q : ℝ → ℝ) : Prop :=
  LipschitzWith rate q ∧ ∀ i ∈ samples, lower i ≤ q (time i) ∧ q (time i) ≤ upper i

private theorem lipschitz_iff_signed_slew {q : ℝ → ℝ} {rate : ℝ≥0} :
    LipschitzWith rate q ↔ ∀ a b, q a ≤ q b + (rate : ℝ) * |a - b| := by
  constructor
  · intro h a b
    have dist := h.dist_le_mul a b
    simp only [Real.dist_eq] at dist
    have forward := (abs_le.mp dist).2
    linarith only [forward]
  · intro h
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq]
    have forward := h a b
    have reverse := h b a
    rw [abs_sub_comm b a] at reverse
    exact abs_le.mpr ⟨by linarith only [reverse], by linarith only [forward]⟩

theorem lowerEnvelopeLipschitz (samples : Finset ι) (present : samples.Nonempty)
    (time lower : ι → ℝ) (rate : ℝ≥0) :
    LipschitzWith rate (lowerEnvelope samples present time lower rate) := by
  apply lipschitz_iff_signed_slew.mpr
  intro a b
  unfold lowerEnvelope
  apply Finset.sup'_le present _
  intro i hi
  have other := Finset.le_sup' (fun j => lower j - (rate : ℝ) * |b - time j|) hi
  have travel := mul_le_mul_of_nonneg_left (abs_sub_le b a (time i)) rate.coe_nonneg
  rw [abs_sub_comm b a, mul_add] at travel
  linarith only [other, travel]

theorem upperEnvelopeLipschitz (samples : Finset ι) (present : samples.Nonempty)
    (time upper : ι → ℝ) (rate : ℝ≥0) :
    LipschitzWith rate (upperEnvelope samples present time upper rate) := by
  apply lipschitz_iff_signed_slew.mpr
  intro a b
  unfold upperEnvelope
  obtain ⟨i, hi, atB⟩ :=
    Finset.exists_mem_eq_inf' present (fun j => upper j + (rate : ℝ) * |b - time j|)
  rw [atB]
  have atA := Finset.inf'_le (fun j => upper j + (rate : ℝ) * |a - time j|) hi
  have travel := mul_le_mul_of_nonneg_left (abs_sub_le a b (time i)) rate.coe_nonneg
  rw [mul_add] at travel
  linarith only [atA, travel]

/-- All ordered band gaps suffice for both envelopes to satisfy all point data. -/
theorem envelopesCompatible {samples : Finset ι} (present : samples.Nonempty)
    {time lower upper : ι → ℝ} {rate : ℝ≥0}
    (gaps : PairwiseGaps samples time lower upper rate) :
    Compatible samples time lower upper rate (lowerEnvelope samples present time lower rate) ∧
      Compatible samples time lower upper rate (upperEnvelope samples present time upper rate) := by
  constructor
  · refine ⟨lowerEnvelopeLipschitz samples present time lower rate, ?_⟩
    intro i hi
    unfold lowerEnvelope
    constructor
    · simpa only [sub_self, abs_zero, mul_zero, sub_zero] using
        Finset.le_sup' (fun j => lower j - (rate : ℝ) * |time i - time j|) hi
    · apply Finset.sup'_le present _
      intro j hj
      have gap := gaps j hj i hi
      rw [abs_sub_comm (time j) (time i)] at gap
      linarith only [gap]
  · refine ⟨upperEnvelopeLipschitz samples present time upper rate, ?_⟩
    intro i hi
    unfold upperEnvelope
    constructor
    · apply Finset.le_inf' present _
      intro j hj
      exact gaps i hi j hj
    · simpa only [sub_self, abs_zero, mul_zero, add_zero] using
        Finset.inf'_le (fun j => upper j + (rate : ℝ) * |time i - time j|) hi

/-- Feasibility is a joint property of the complete set of intervals. -/
theorem compatible_iff_pairwise_gaps {samples : Finset ι} (present : samples.Nonempty)
    {time lower upper : ι → ℝ} {rate : ℝ≥0} :
    (∃ q, Compatible samples time lower upper rate q) ↔ PairwiseGaps samples time lower upper rate := by
  constructor
  · rintro ⟨q, slew, atAnchor⟩ i hi j hj
    have move := lipschitz_iff_signed_slew.mp slew (time i) (time j)
    exact (atAnchor i hi).1.trans (move.trans (add_le_add_right (atAnchor j hj).2 _))
  · intro gaps
    exact ⟨lowerEnvelope samples present time lower rate, (envelopesCompatible present gaps).1⟩

/-- One signal must satisfy all the cone constraints simultaneously. -/
theorem compatible_between_envelopes {samples : Finset ι} (present : samples.Nonempty)
    {time lower upper : ι → ℝ} {rate : ℝ≥0} {q : ℝ → ℝ}
    (compatible : Compatible samples time lower upper rate q) (t : ℝ) :
    lowerEnvelope samples present time lower rate t ≤ q t ∧
      q t ≤ upperEnvelope samples present time upper rate t := by
  have slew := lipschitz_iff_signed_slew.mp compatible.1
  unfold lowerEnvelope upperEnvelope
  constructor
  · apply Finset.sup'_le present _
    intro i hi
    have move := slew (time i) t
    rw [abs_sub_comm (time i) t] at move
    linarith only [move, (compatible.2 i hi).1]
  · apply Finset.le_inf' present _
    intro i hi
    exact (slew t (time i)).trans (add_le_add_right (compatible.2 i hi).2 _)

/-- Between adjacent labels, the full envelopes equal the cones from the two
globally tightened endpoints. Nonadjacent original constraints were already
carried into the endpoint values. No temporal interpolation is assumed. -/
theorem adjacent_tightened_cones {samples : Finset ι} (present : samples.Nonempty)
    (time lower upper : ι → ℝ) (rate : ℝ≥0) {i j : ι}
    {t : ℝ} (between : time i ≤ t ∧ t ≤ time j)
    (adjacent : ∀ k ∈ samples, time k ≤ time i ∨ time j ≤ time k) :
    let lo := lowerEnvelope samples present time lower rate
    let hi := upperEnvelope samples present time upper rate
    lo t = max (lo (time i) - (rate : ℝ) * (t - time i)) (lo (time j) - (rate : ℝ) * (time j - t)) ∧
    hi t = min (hi (time i) + (rate : ℝ) * (t - time i)) (hi (time j) + (rate : ℝ) * (time j - t)) := by
  let lo := lowerEnvelope samples present time lower rate
  let hi := upperEnvelope samples present time upper rate
  have loSlew : ∀ a b, lo a ≤ lo b + (rate : ℝ) * |a - b| :=
    lipschitz_iff_signed_slew.mp (lowerEnvelopeLipschitz samples present time lower rate)
  have hiSlew : ∀ a b, hi a ≤ hi b + (rate : ℝ) * |a - b| :=
    lipschitz_iff_signed_slew.mp (upperEnvelopeLipschitz samples present time upper rate)
  change lo t = max (lo (time i) - (rate : ℝ) * (t - time i)) (lo (time j) - (rate : ℝ) * (time j - t)) ∧
    hi t = min (hi (time i) + (rate : ℝ) * (t - time i)) (hi (time j) + (rate : ℝ) * (time j - t))
  have loStart := loSlew (time i) t
  have loEnd := loSlew (time j) t
  have hiStart := hiSlew t (time i)
  have hiEnd := hiSlew t (time j)
  rw [abs_of_nonpos (sub_nonpos.mpr between.1), neg_sub] at loStart
  rw [abs_of_nonneg (sub_nonneg.mpr between.2)] at loEnd
  rw [abs_of_nonneg (sub_nonneg.mpr between.1)] at hiStart
  rw [abs_of_nonpos (sub_nonpos.mpr between.2), neg_sub] at hiEnd
  constructor
  · refine le_antisymm ?_ (max_le (by linarith only [loStart]) (by linarith only [loEnd]))
    change samples.sup' present (fun k => lower k - (rate : ℝ) * |t - time k|) ≤ _
    apply Finset.sup'_le present _
    intro k hk
    rcases adjacent k hk with before | after
    · have endpoint : lower k - (rate : ℝ) * |time i - time k| ≤ lo (time i) :=
        Finset.le_sup' (fun q => lower q - (rate : ℝ) * |time i - time q|) hk
      rw [abs_of_nonneg (sub_nonneg.mpr before)] at endpoint
      apply le_trans _ (le_max_left _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr (before.trans between.1))]
      nlinarith only [endpoint]
    · have endpoint : lower k - (rate : ℝ) * |time j - time k| ≤ lo (time j) :=
        Finset.le_sup' (fun q => lower q - (rate : ℝ) * |time j - time q|) hk
      rw [abs_of_nonpos (sub_nonpos.mpr after), neg_sub] at endpoint
      apply le_trans _ (le_max_right _ _)
      rw [abs_of_nonpos (sub_nonpos.mpr (between.2.trans after)), neg_sub]
      nlinarith only [endpoint]
  · refine le_antisymm (le_min hiStart hiEnd) ?_
    change _ ≤ samples.inf' present (fun k => upper k + (rate : ℝ) * |t - time k|)
    apply Finset.le_inf' present _
    intro k hk
    rcases adjacent k hk with before | after
    · have endpoint : hi (time i) ≤ upper k + (rate : ℝ) * |time i - time k| :=
        Finset.inf'_le (fun q => upper q + (rate : ℝ) * |time i - time q|) hk
      rw [abs_of_nonneg (sub_nonneg.mpr before)] at endpoint
      apply le_trans (min_le_left _ _) _
      rw [abs_of_nonneg (sub_nonneg.mpr (before.trans between.1))]
      nlinarith only [endpoint]
    · have endpoint : hi (time j) ≤ upper k + (rate : ℝ) * |time j - time k| :=
        Finset.inf'_le (fun q => upper q + (rate : ℝ) * |time j - time q|) hk
      rw [abs_of_nonpos (sub_nonpos.mpr after), neg_sub] at endpoint
      apply le_trans (min_le_right _ _) _
      rw [abs_of_nonpos (sub_nonpos.mpr (between.2.trans after)), neg_sub]
      nlinarith only [endpoint]

/-- With a feasible roster, the upper envelope and the low threshold attain
the permissive decision at each queried time. -/
theorem possible_hit_iff_upper_envelope {samples : Finset ι} (present : samples.Nonempty)
    {time lower upper : ι → ℝ} {rate : ℝ≥0}
    (gaps : PairwiseGaps samples time lower upper rate)
    {thresholdLo thresholdHi : ℝ} (thresholdOrdered : thresholdLo ≤ thresholdHi) (t : ℝ) :
    (∃ q, Compatible samples time lower upper rate q ∧
      ∃ threshold ∈ Icc thresholdLo thresholdHi, threshold ≤ q t) ↔
    thresholdLo ≤ upperEnvelope samples present time upper rate t := by
  constructor
  · rintro ⟨q, hq, threshold, inside, hit⟩
    exact inside.1.trans (hit.trans (compatible_between_envelopes present hq t).2)
  · intro hit
    exact ⟨_, (envelopesCompatible present gaps).2, thresholdLo, ⟨le_rfl, thresholdOrdered⟩, hit⟩

/-- A hit means equality or exceedance. The minimum is over the original
closed span, even when the trace can fall and rise again. -/
def FirstAttainment (q : ℝ → ℝ) (threshold a b t : ℝ) : Prop :=
  t ∈ Icc a b ∧ threshold ≤ q t ∧
    ∀ u ∈ Icc a b, threshold ≤ q u → t ≤ u

private theorem firstAttainment_exists {q : ℝ → ℝ} {threshold a b witness : ℝ}
    (continuous : Continuous q) (inside : witness ∈ Icc a b) (hit : threshold ≤ q witness) :
    ∃ t, FirstAttainment q threshold a b t := by
  let hits := {t : ℝ | threshold ≤ q t}
  have closed : IsClosed hits := isClosed_le continuous_const continuous
  obtain ⟨first, member, minimal⟩ := (isCompact_Icc.inter_right closed).exists_isMinOn
    ⟨witness, inside, hit⟩ (continuous_id.continuousOn : ContinuousOn (fun t : ℝ => t) (Icc a b ∩ hits))
  exact ⟨first, member.1, member.2, fun u hu uh => isMinOn_iff.mp minimal u ⟨hu, uh⟩⟩

/-- If the lower envelope reaches the high threshold within the span, the
first times of the two extremal signals are attained sharp outer times for
all compatible signals and all admissible constant thresholds. -/
theorem firstAttainment_sharp_bounds {samples : Finset ι} (present : samples.Nonempty)
    {time lower upper : ι → ℝ} {rate : ℝ≥0}
    (gaps : PairwiseGaps samples time lower upper rate)
    {thresholdLo thresholdHi a b witness : ℝ} (thresholdOrdered : thresholdLo ≤ thresholdHi)
    (inside : witness ∈ Icc a b)
    (definiteHit : thresholdHi ≤ lowerEnvelope samples present time lower rate witness) :
    ∃ earliest latest,
      FirstAttainment (upperEnvelope samples present time upper rate) thresholdLo a b earliest ∧
      FirstAttainment (lowerEnvelope samples present time lower rate) thresholdHi a b latest ∧
      ∀ q, Compatible samples time lower upper rate q →
        ∀ threshold ∈ Icc thresholdLo thresholdHi,
          ∃ first, FirstAttainment q threshold a b first ∧ earliest ≤ first ∧ first ≤ latest := by
  have bands := envelopesCompatible present gaps
  have witnessedAbove := (compatible_between_envelopes present bands.1 witness).2
  obtain ⟨earliest, firstUpper⟩ := firstAttainment_exists bands.2.1.continuous inside
    (thresholdOrdered.trans (definiteHit.trans witnessedAbove))
  obtain ⟨latest, firstLower⟩ := firstAttainment_exists bands.1.1.continuous inside definiteHit
  refine ⟨earliest, latest, firstUpper, firstLower, ?_⟩
  intro q hq threshold thresholdInside
  have highByLatest := thresholdInside.2.trans
    (firstLower.2.1.trans (compatible_between_envelopes present hq latest).1)
  obtain ⟨first, trueFirst⟩ := firstAttainment_exists hq.1.continuous firstLower.1 highByLatest
  have allowedUpper := thresholdInside.1.trans
    (trueFirst.2.1.trans (compatible_between_envelopes present hq first).2)
  exact ⟨first, trueFirst, firstUpper.2.2 first trueFirst.1 allowedUpper,
    trueFirst.2.2 latest firstLower.1 highByLatest⟩

end

end GeoLean.Numerics.LipschitzPointPassage
