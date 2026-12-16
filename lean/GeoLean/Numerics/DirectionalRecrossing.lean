import GeoLean.Numerics.LipschitzPointPassageIntervals
import Mathlib.Topology.Order.IntermediateValue

/-!
# Conditional directional recrossing from continuous enclosures

The lower and upper envelopes enclose one continuous trajectory. An actual
threshold is one constant drawn from a closed interval. Envelope overlap
is necessary for equality, including a touch, and strict anchors of opposite
sign certify an intervening equality. Alternating anchors can certify
several separate transitions without identifying a unique zero, derivative,
or maximum number of recrossings.
-/

namespace GeoLean.Numerics.DirectionalRecrossing

open Set

/-- A necessary region for equality with some admissible fixed threshold. -/
def possibleRegion (lower upper : ℝ → ℝ) (thresholdLo thresholdHi : ℝ) : Set ℝ :=
  {t | lower t ≤ thresholdHi ∧ thresholdLo ≤ upper t}

def EnclosesOn (lower upper trajectory : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, lower t ≤ trajectory t ∧ trajectory t ≤ upper t

theorem possibleRegion_closed {lower upper : ℝ → ℝ} {thresholdLo thresholdHi : ℝ}
    (lowerContinuous : Continuous lower) (upperContinuous : Continuous upper) :
    IsClosed (possibleRegion lower upper thresholdLo thresholdHi) := by
  have left : IsClosed {t : ℝ | lower t ≤ thresholdHi} := isClosed_le lowerContinuous continuous_const
  have right : IsClosed {t : ℝ | thresholdLo ≤ upper t} := isClosed_le continuous_const upperContinuous
  exact left.inter right

/-- Overlap identifies a level shared by the two pointwise intervals.
    It does not identify one trajectory realizing equality at several times. -/
theorem possibleRegion_iff_overlap {lower upper : ℝ → ℝ} {thresholdLo thresholdHi t : ℝ}
    (envelopeOrdered : lower t ≤ upper t) (thresholdOrdered : thresholdLo ≤ thresholdHi) :
    t ∈ possibleRegion lower upper thresholdLo thresholdHi ↔
      ∃ z ∈ Icc thresholdLo thresholdHi, z ∈ Icc (lower t) (upper t) := by
  constructor
  · rintro ⟨lowerAllowed, upperAllowed⟩
    exact ⟨max (lower t) thresholdLo,
      ⟨le_max_right _ _, max_le lowerAllowed thresholdOrdered⟩,
      ⟨le_max_left _ _, max_le envelopeOrdered upperAllowed⟩⟩
  · rintro ⟨z, threshold, enclosure⟩
    exact ⟨enclosure.1.trans threshold.2, threshold.1.trans enclosure.2⟩

theorem equality_in_possibleRegion {lower upper trajectory : ℝ → ℝ}
    {thresholdLo thresholdHi threshold t : ℝ}
    (thresholdInside : threshold ∈ Icc thresholdLo thresholdHi)
    (enclosed : lower t ≤ trajectory t ∧ trajectory t ≤ upper t)
    (hit : trajectory t = threshold) :
    t ∈ possibleRegion lower upper thresholdLo thresholdHi := by
  exact ⟨(enclosed.1.trans_eq hit).trans thresholdInside.2,
    thresholdInside.1.trans (hit.symm.trans_le enclosed.2)⟩

theorem outside_possibleRegion_ne {lower upper trajectory : ℝ → ℝ}
    {thresholdLo thresholdHi threshold t : ℝ}
    (thresholdInside : threshold ∈ Icc thresholdLo thresholdHi)
    (enclosed : lower t ≤ trajectory t ∧ trajectory t ≤ upper t)
    (outside : t ∉ possibleRegion lower upper thresholdLo thresholdHi) :
    trajectory t ≠ threshold :=
  fun equality => outside (equality_in_possibleRegion thresholdInside enclosed equality)

/-- Any supplied cover of the possible region covers every actual equality
    on the enclosed support, even when the trajectory only touches the level. -/
theorem equality_subset_of_possible_cover {lower upper trajectory : ℝ → ℝ}
    {thresholdLo thresholdHi threshold : ℝ} {s cover : Set ℝ}
    (thresholdInside : threshold ∈ Icc thresholdLo thresholdHi)
    (enclosed : EnclosesOn lower upper trajectory s)
    (covers : s ∩ possibleRegion lower upper thresholdLo thresholdHi ⊆ cover) :
    s ∩ {t | trajectory t = threshold} ⊆ cover := by
  intro t ht
  exact covers ⟨ht.1, equality_in_possibleRegion thresholdInside (enclosed t ht.1) ht.2⟩

inductive Direction where
  | rising
  | falling

def CertainAnchors (direction : Direction) (lower upper : ℝ → ℝ)
    (thresholdLo thresholdHi a b : ℝ) : Prop :=
  match direction with
  | .rising => upper a < thresholdLo ∧ thresholdHi < lower b
  | .falling => thresholdHi < lower a ∧ upper b < thresholdLo

def DirectionalSigns (direction : Direction) (trajectory : ℝ → ℝ) (threshold a b : ℝ) : Prop :=
  match direction with
  | .rising => trajectory a < threshold ∧ threshold < trajectory b
  | .falling => threshold < trajectory a ∧ trajectory b < threshold

theorem certain_anchors_directional_signs {lower upper trajectory : ℝ → ℝ}
    {thresholdLo thresholdHi threshold a b : ℝ} {direction : Direction}
    (ordered : a ≤ b) (thresholdInside : threshold ∈ Icc thresholdLo thresholdHi)
    (enclosed : EnclosesOn lower upper trajectory (Icc a b))
    (anchors : CertainAnchors direction lower upper thresholdLo thresholdHi a b) :
    DirectionalSigns direction trajectory threshold a b := by
  have left := enclosed a ⟨le_rfl, ordered⟩
  have right := enclosed b ⟨ordered, le_rfl⟩
  cases direction with
  | rising =>
    exact ⟨(left.2.trans_lt anchors.1).trans_le thresholdInside.1,
      (thresholdInside.2.trans_lt anchors.2).trans_le right.1⟩
  | falling =>
    exact ⟨(thresholdInside.2.trans_lt anchors.1).trans_le left.1,
      (right.2.trans_lt anchors.2).trans_le thresholdInside.1⟩

theorem certain_anchors_outside {lower upper : ℝ → ℝ}
    {thresholdLo thresholdHi a b : ℝ} {direction : Direction}
    (anchors : CertainAnchors direction lower upper thresholdLo thresholdHi a b) :
    a ∉ possibleRegion lower upper thresholdLo thresholdHi ∧
      b ∉ possibleRegion lower upper thresholdLo thresholdHi := by
  cases direction with
  | rising =>
    exact ⟨fun h => (not_lt_of_ge h.2) anchors.1, fun h => (not_lt_of_ge h.1) anchors.2⟩
  | falling =>
    exact ⟨fun h => (not_lt_of_ge h.1) anchors.1, fun h => (not_lt_of_ge h.2) anchors.2⟩

/-- Strict anchors stay out of the inclusive possible region. Consequently
    its restriction to the open bracket is still compact. -/
theorem possibleRegion_between_anchors_compact {lower upper : ℝ → ℝ}
    {thresholdLo thresholdHi a b : ℝ} {direction : Direction}
    (lowerContinuous : Continuous lower) (upperContinuous : Continuous upper)
    (anchors : CertainAnchors direction lower upper thresholdLo thresholdHi a b) :
    IsCompact (Ioo a b ∩ possibleRegion lower upper thresholdLo thresholdHi) := by
  have outside := certain_anchors_outside anchors
  have same : Ioo a b ∩ possibleRegion lower upper thresholdLo thresholdHi =
      Icc a b ∩ possibleRegion lower upper thresholdLo thresholdHi := by
    ext t
    constructor
    · intro h
      exact ⟨⟨h.1.1.le, h.1.2.le⟩, h.2⟩
    · intro h
      have after : a < t := lt_of_le_of_ne h.1.1 (fun equal => outside.1 (equal.symm ▸ h.2))
      have before : t < b := lt_of_le_of_ne h.1.2 (fun equal => outside.2 (equal ▸ h.2))
      exact ⟨⟨after, before⟩, h.2⟩
  rw [same]
  exact isCompact_Icc.inter_right (possibleRegion_closed lowerContinuous upperContinuous)

/-- One directional sign bracket for every trajectory satisfying the
    enclosure, using the same actual constant threshold at both ends. -/
theorem directional_equality_in_bracket {lower upper trajectory : ℝ → ℝ}
    {thresholdLo thresholdHi threshold a b : ℝ} {direction : Direction}
    (ordered : a < b) (continuous : ContinuousOn trajectory (Icc a b))
    (thresholdInside : threshold ∈ Icc thresholdLo thresholdHi)
    (enclosed : EnclosesOn lower upper trajectory (Icc a b))
    (anchors : CertainAnchors direction lower upper thresholdLo thresholdHi a b) :
    DirectionalSigns direction trajectory threshold a b ∧
      ∃ t ∈ Ioo a b, t ∈ possibleRegion lower upper thresholdLo thresholdHi ∧ trajectory t = threshold := by
  have signs := certain_anchors_directional_signs ordered.le thresholdInside enclosed anchors
  have place {t : ℝ} (inside : t ∈ Ioo a b) (hit : trajectory t = threshold) :
      t ∈ possibleRegion lower upper thresholdLo thresholdHi :=
    equality_in_possibleRegion thresholdInside (enclosed t ⟨inside.1.le, inside.2.le⟩) hit
  refine ⟨signs, ?_⟩
  cases direction with
  | rising =>
    obtain ⟨t, inside, hit⟩ := intermediate_value_Ioo ordered.le continuous signs
    exact ⟨t, inside, place inside hit, hit⟩
  | falling =>
    obtain ⟨t, inside, hit⟩ := intermediate_value_Ioo' ordered.le continuous signs
    exact ⟨t, inside, place inside hit, hit⟩

def AnchorMatches (lower upper : ℝ → ℝ) (thresholdLo thresholdHi : ℝ) (low : Bool) (t : ℝ) : Prop :=
  if low then upper t < thresholdLo else thresholdHi < lower t

def directionFromLow (low : Bool) : Direction :=
  if low then .rising else .falling

theorem adjacent_open_brackets_disjoint {n : ℕ} {clock : Fin (n + 1) → ℝ} (ordered : StrictMono clock)
    {i j : Fin n} (earlier : i < j) :
    Disjoint (Ioo (clock i.castSucc) (clock i.succ)) (Ioo (clock j.castSucc) (clock j.succ)) := by
  have orderedIndices : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt earlier
  have separated := ordered.monotone orderedIndices
  rw [Set.disjoint_left]
  intro t left right
  exact (not_lt_of_ge left.2.le) (separated.trans_lt right.1)

/-- Alternating definite anchors bound the number of distinct directional
    transitions from below. Each bracket has a witnessed equality and
    strict endpoint signs for the same trajectory and fixed threshold. -/
theorem alternating_directional_brackets {n : ℕ} {clock : Fin (n + 1) → ℝ}
    {lower upper trajectory : ℝ → ℝ} {thresholdLo thresholdHi threshold : ℝ}
    (ordered : StrictMono clock) (low : Fin (n + 1) → Bool)
    (alternating : ∀ i : Fin n, low i.succ = !(low i.castSucc))
    (anchors : ∀ i, AnchorMatches lower upper thresholdLo thresholdHi (low i) (clock i))
    (continuous : ∀ i : Fin n, ContinuousOn trajectory (Icc (clock i.castSucc) (clock i.succ)))
    (enclosed : ∀ i : Fin n, EnclosesOn lower upper trajectory (Icc (clock i.castSucc) (clock i.succ)))
    (thresholdInside : threshold ∈ Icc thresholdLo thresholdHi) :
    ∃ witness : Fin n → ℝ, StrictMono witness ∧ ∀ i : Fin n,
      witness i ∈ Ioo (clock i.castSucc) (clock i.succ) ∧
      witness i ∈ possibleRegion lower upper thresholdLo thresholdHi ∧
      trajectory (witness i) = threshold ∧
      DirectionalSigns (directionFromLow (low i.castSucc)) trajectory threshold
        (clock i.castSucc) (clock i.succ) := by
  classical
  have each (i : Fin n) : ∃ t,
      t ∈ Ioo (clock i.castSucc) (clock i.succ) ∧
      t ∈ possibleRegion lower upper thresholdLo thresholdHi ∧ trajectory t = threshold ∧
      DirectionalSigns (directionFromLow (low i.castSucc)) trajectory threshold
        (clock i.castSucc) (clock i.succ) := by
    have endpoints : i.castSucc < i.succ := by
      change i.val < i.val + 1
      exact Nat.lt_succ_self _
    have bracket : CertainAnchors (directionFromLow (low i.castSucc)) lower upper thresholdLo thresholdHi
        (clock i.castSucc) (clock i.succ) := by
      cases side : low i.castSucc with
      | false =>
        have after : low i.succ = true := by simpa [side] using alternating i
        simpa [directionFromLow, CertainAnchors, side] using And.intro
          (show thresholdHi < lower (clock i.castSucc) by
            simpa [AnchorMatches, side] using anchors i.castSucc)
          (show upper (clock i.succ) < thresholdLo by
            simpa [AnchorMatches, after] using anchors i.succ)
      | true =>
        have after : low i.succ = false := by simpa [side] using alternating i
        simpa [directionFromLow, CertainAnchors, side] using And.intro
          (show upper (clock i.castSucc) < thresholdLo by
            simpa [AnchorMatches, side] using anchors i.castSucc)
          (show thresholdHi < lower (clock i.succ) by
            simpa [AnchorMatches, after] using anchors i.succ)
    obtain ⟨signs, t, inside, possible, hit⟩ :=
      directional_equality_in_bracket (ordered endpoints) (continuous i) thresholdInside (enclosed i) bracket
    exact ⟨t, inside, possible, hit, signs⟩
  let witness : Fin n → ℝ := fun i => Classical.choose (each i)
  have inside (i : Fin n) :
      witness i ∈ Ioo (clock i.castSucc) (clock i.succ) ∧
      witness i ∈ possibleRegion lower upper thresholdLo thresholdHi ∧
      trajectory (witness i) = threshold ∧
      DirectionalSigns (directionFromLow (low i.castSucc)) trajectory threshold
        (clock i.castSucc) (clock i.succ) :=
    Classical.choose_spec (each i)
  refine ⟨witness, ?_, inside⟩
  intro i j earlier
  have orderedIndices : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact Nat.succ_le_of_lt earlier
  exact ((inside i).1.2.trans_le (ordered.monotone orderedIndices)).trans (inside j).1.1

/-- Direct application to the same compatible trajectories used in the
    sharp Lipschitz first-attainment result. -/
theorem compatible_directional_bracket {ι : Type*} {samples : Finset ι} (present : samples.Nonempty)
    {time lower upper : ι → ℝ} {rate : NNReal} {trajectory : ℝ → ℝ}
    {thresholdLo thresholdHi threshold a b : ℝ} {direction : Direction}
    (compatible : LipschitzPointPassage.Compatible samples time lower upper rate trajectory)
    (ordered : a < b) (thresholdInside : threshold ∈ Icc thresholdLo thresholdHi)
    (anchors : CertainAnchors direction
      (LipschitzPointPassage.lowerEnvelope samples present time lower rate)
      (LipschitzPointPassage.upperEnvelope samples present time upper rate) thresholdLo thresholdHi a b) :
    DirectionalSigns direction trajectory threshold a b ∧
      ∃ t ∈ Ioo a b, t ∈ possibleRegion
        (LipschitzPointPassage.lowerEnvelope samples present time lower rate)
        (LipschitzPointPassage.upperEnvelope samples present time upper rate) thresholdLo thresholdHi ∧
        trajectory t = threshold := by
  exact directional_equality_in_bracket ordered compatible.1.continuous.continuousOn thresholdInside
    (fun t _ => LipschitzPointPassage.compatible_between_envelopes present compatible t) anchors

/-- At one queried time the inclusive possible region is exact for the
    compatible Lipschitz family. The realizing threshold is one constant,
    and its trajectory need not realize a different queried time. -/
theorem possibleRegion_iff_compatible_equality {ι : Type*} {samples : Finset ι} (present : samples.Nonempty)
    {time lower upper : ι → ℝ} {rate : NNReal}
    (gaps : LipschitzPointPassage.PairwiseGaps samples time lower upper rate)
    {thresholdLo thresholdHi : ℝ} (thresholdOrdered : thresholdLo ≤ thresholdHi) (t : ℝ) :
    t ∈ possibleRegion
        (LipschitzPointPassage.lowerEnvelope samples present time lower rate)
        (LipschitzPointPassage.upperEnvelope samples present time upper rate) thresholdLo thresholdHi ↔
      ∃ q, LipschitzPointPassage.Compatible samples time lower upper rate q ∧
        ∃ threshold ∈ Icc thresholdLo thresholdHi, q t = threshold := by
  let lo := LipschitzPointPassage.lowerEnvelope samples present time lower rate
  let hi := LipschitzPointPassage.upperEnvelope samples present time upper rate
  change t ∈ possibleRegion lo hi thresholdLo thresholdHi ↔
    ∃ q, LipschitzPointPassage.Compatible samples time lower upper rate q ∧
      ∃ threshold ∈ Icc thresholdLo thresholdHi, q t = threshold
  constructor
  · intro possible
    obtain ⟨lowerCompatible, upperCompatible⟩ := LipschitzPointPassage.envelopesCompatible present gaps
    have ordered (x : ℝ) : lo x ≤ hi x :=
      (LipschitzPointPassage.compatible_between_envelopes present lowerCompatible x).2
    obtain ⟨z, threshold, zInside⟩ :=
      (possibleRegion_iff_overlap (ordered t) thresholdOrdered).mp possible
    let q := fun x => max (lo x) (min z (hi x))
    have lowerSlew : LipschitzWith rate lo := lowerCompatible.1
    have upperSlew : LipschitzWith rate hi := upperCompatible.1
    have compatible : LipschitzPointPassage.Compatible samples time lower upper rate q := by
      refine ⟨?_, ?_⟩
      · simpa only [q, max_self] using lowerSlew.max (upperSlew.const_min z)
      · intro i member
        have below : lower i ≤ lo (time i) := (lowerCompatible.2 i member).1
        have above : hi (time i) ≤ upper i := (upperCompatible.2 i member).2
        exact ⟨below.trans (le_max_left _ _),
          (max_le (ordered (time i)) (min_le_right _ _)).trans above⟩
    refine ⟨q, compatible, z, threshold, ?_⟩
    simp only [q, min_eq_left zInside.2, max_eq_right zInside.1]
  · rintro ⟨q, compatible, threshold, thresholdInside, hit⟩
    exact equality_in_possibleRegion thresholdInside
      (LipschitzPointPassage.compatible_between_envelopes present compatible t) hit

/-- On an adjacent positive-slew segment the exact equality-possibility
    region is the intersection of two clipped upper-cone pieces. Negation
    turns the lower-envelope gate into an upper-cone gate as well. -/
theorem adjacent_possibleRegion_eq_clipped {ι : Type*} {samples : Finset ι} (present : samples.Nonempty)
    (time lower upper : ι → ℝ) (rate : NNReal) (positive : 0 < (rate : ℝ)) {i j : ι}
    (adjacent : ∀ k ∈ samples, time k ≤ time i ∨ time j ≤ time k)
    (thresholdLo thresholdHi : ℝ) :
    let lo := LipschitzPointPassage.lowerEnvelope samples present time lower rate
    let hi := LipschitzPointPassage.upperEnvelope samples present time upper rate
    let left := time i
    let right := time j
    Icc left right ∩ possibleRegion lo hi thresholdLo thresholdHi =
      Icc (max (LipschitzPointPassage.possibleEnter left (hi left) rate thresholdLo)
               (LipschitzPointPassage.possibleEnter left (-lo left) rate (-thresholdHi)))
          (min (LipschitzPointPassage.possibleLeave right (hi right) rate thresholdLo)
               (LipschitzPointPassage.possibleLeave right (-lo right) rate (-thresholdHi))) := by
  let lo := LipschitzPointPassage.lowerEnvelope samples present time lower rate
  let hi := LipschitzPointPassage.upperEnvelope samples present time upper rate
  let left := time i
  let right := time j
  let enter := LipschitzPointPassage.possibleEnter (K := ℝ)
  let leave := LipschitzPointPassage.possibleLeave (K := ℝ)
  change Icc left right ∩ possibleRegion lo hi thresholdLo thresholdHi =
    Icc (max (enter left (hi left) rate thresholdLo) (enter left (-lo left) rate (-thresholdHi)))
        (min (leave right (hi right) rate thresholdLo) (leave right (-lo right) rate (-thresholdHi)))
  calc
    _ = Icc (enter left (hi left) rate thresholdLo) (leave right (hi right) rate thresholdLo) ∩
          Icc (enter left (-lo left) rate (-thresholdHi)) (leave right (-lo right) rate (-thresholdHi)) := by
      ext t
      have upperClip := LipschitzPointPassage.upperEnvelope_hit_iff_mem_clipped
        present time lower upper rate positive adjacent (t := t) (level := thresholdLo)
      have lowerClip := LipschitzPointPassage.upperCone_hit_iff_mem_clipped
        (left := left) (right := right) (upperLeft := -lo left) (upperRight := -lo right)
        (t := t) (level := -thresholdHi) positive
      have dual (inside : t ∈ Icc left right) :
          -lo t = min (-lo left + (rate : ℝ) * (t - left))
                      (-lo right + (rate : ℝ) * (right - t)) := by
        have cone := (LipschitzPointPassage.adjacent_tightened_cones
          present time lower upper rate inside adjacent).1
        change lo t = max (lo left - (rate : ℝ) * (t - left))
                          (lo right - (rate : ℝ) * (right - t)) at cone
        rw [cone, ← min_neg_neg]
        congr 1 <;> ring
      constructor
      · rintro ⟨inside, lowerGate, upperGate⟩
        exact ⟨upperClip.mp ⟨inside, upperGate⟩,
          lowerClip.mp ⟨inside, (neg_le_neg lowerGate).trans_eq (dual inside)⟩⟩
      · rintro ⟨upperGate, lowerGate⟩
        obtain ⟨inside, upperBound⟩ := upperClip.mpr upperGate
        have lowerBound := (lowerClip.mpr lowerGate).2
        rw [← dual inside] at lowerBound
        exact ⟨inside, le_of_neg_le_neg lowerBound, upperBound⟩
    _ = _ := by
      ext t
      simp only [mem_inter_iff, mem_Icc, max_le_iff, le_min_iff]
      tauto

end GeoLean.Numerics.DirectionalRecrossing
