import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Exact projected intersections and conditional error bounds for fixed survey gates. -/
namespace GeoLean.RiverFormation.R03.MigrationGate

abbrev Point := ℚ × ℚ

structure Gate where
  start : Point
  direction : Point

def interpolate (a b : Point) (u : ℚ) : Point :=
  (a.1 + u * (b.1 - a.1), a.2 + u * (b.2 - a.2))

def Gate.squaredLength (gate : Gate) : ℚ := gate.direction.1 ^ 2 + gate.direction.2 ^ 2

def Gate.side (gate : Gate) (p : Point) : ℚ :=
  gate.direction.1 * (p.2 - gate.start.2) - gate.direction.2 * (p.1 - gate.start.1)

def Gate.along (gate : Gate) (p : Point) : ℚ :=
  (gate.direction.1 * (p.1 - gate.start.1) + gate.direction.2 * (p.2 - gate.start.2)) /
    gate.squaredLength

def Gate.segmentParameter (gate : Gate) (a b : Point) : ℚ :=
  -gate.side a / (gate.side b - gate.side a)

def Gate.segmentStation (gate : Gate) (a b : Point) : ℚ :=
  (gate.side b * gate.along a - gate.side a * gate.along b) / (gate.side b - gate.side a)

private theorem Gate.side_affine (gate : Gate) (a b : Point) (u : ℚ) :
    gate.side (interpolate a b u) = gate.side a + u * (gate.side b - gate.side a) := by
  simp only [Gate.side, interpolate]
  ring

private theorem Gate.along_affine (gate : Gate) (a b : Point) (u : ℚ) :
    gate.along (interpolate a b u) = gate.along a + u * (gate.along b - gate.along a) := by
  simp only [Gate.along, interpolate]
  ring

/-- On a nondegenerate gate's line the computed fraction determines both projected coordinates. -/
theorem Gate.on_line (gate : Gate) (p : Point) (length : 0 < gate.squaredLength)
    (onLine : gate.side p = 0) :
    p = (gate.start.1 + gate.along p * gate.direction.1,
      gate.start.2 + gate.along p * gate.direction.2) := by
  unfold Gate.side at onLine
  apply Prod.ext
  · change p.1 = gate.start.1 + gate.along p * gate.direction.1
    unfold Gate.along
    field_simp [ne_of_gt length]
    unfold Gate.squaredLength
    linear_combination -gate.direction.2 * onLine
  · change p.2 = gate.start.2 + gate.along p * gate.direction.2
    unfold Gate.along
    field_simp [ne_of_gt length]
    unfold Gate.squaredLength
    linear_combination gate.direction.1 * onLine

/-- Opposite strict signs yield one interior segment event with the computed projected station. -/
theorem Gate.transverse_station (gate : Gate) (a b : Point)
    (crosses : gate.side a < 0 ∧ 0 < gate.side b ∨ gate.side b < 0 ∧ 0 < gate.side a) :
    let parameter := gate.segmentParameter a b
    0 < parameter ∧ parameter < 1 ∧ gate.side (interpolate a b parameter) = 0 ∧
      gate.along (interpolate a b parameter) = gate.segmentStation a b ∧
      ∀ other, gate.side (interpolate a b other) = 0 → other = parameter := by
  dsimp only
  have nonzero : gate.side b - gate.side a ≠ 0 := by
    rcases crosses with ⟨left, right⟩ | ⟨right, left⟩ <;> linarith
  have cancel : gate.segmentParameter a b * (gate.side b - gate.side a) = -gate.side a := by
    exact div_mul_cancel₀ _ nonzero
  have interior : 0 < gate.segmentParameter a b ∧ gate.segmentParameter a b < 1 := by
    unfold Gate.segmentParameter
    rcases crosses with ⟨left, right⟩ | ⟨right, left⟩
    · have positive : 0 < gate.side b - gate.side a := by linarith
      exact ⟨div_pos (by linarith) positive, (div_lt_iff₀ positive).2 (by linarith)⟩
    · have negative : gate.side b - gate.side a < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg (by linarith) negative,
        (div_lt_iff_of_neg negative).2 (by linarith)⟩
  refine ⟨interior.1, interior.2, ?_, ?_, ?_⟩
  · rw [gate.side_affine, cancel]
    ring
  · rw [gate.along_affine]
    unfold Gate.segmentParameter Gate.segmentStation
    field_simp [nonzero]
    ring
  · intro other hits
    rw [gate.side_affine] at hits
    have zero : (other - gate.segmentParameter a b) * (gate.side b - gate.side a) = 0 := by
      rw [sub_mul, cancel]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right nonzero)

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Band.Contains (band : Band) (quantity : ℝ) : Prop :=
  (band.lower : ℝ) ≤ quantity ∧ quantity ≤ (band.upper : ℝ)

def station (length : Band) (fraction radius : ℚ) : Band :=
  ⟨length.lower * fraction - radius, length.upper * fraction + radius⟩

def Band.sub (left right : Band) : Band := ⟨left.lower - right.upper, left.upper - right.lower⟩

def Band.absolute (band : Band) : Band :=
  ⟨max 0 (max band.lower (-band.upper)), max |band.lower| |band.upper|⟩

def Band.normalized (band : Band) (scale : ℚ) : Band := ⟨band.lower / scale, band.upper / scale⟩

def relativeGain (candidate persistence : Band) : Band :=
  ⟨1 - candidate.upper / persistence.lower, 1 - candidate.lower / persistence.upper⟩

/-- A checked squared-length enclosure bounds the positive metric length of the gate. -/
theorem length_contains {band : Band} {length : ℝ} {gate : Gate}
    (nonnegative : 0 ≤ length) (lowerNonnegative : 0 ≤ band.lower)
    (squared : length ^ 2 = (gate.squaredLength : ℝ))
    (bounds : band.lower ^ 2 ≤ gate.squaredLength ∧ gate.squaredLength ≤ band.upper ^ 2)
    (upperNonnegative : 0 ≤ band.upper) : band.Contains length := by
  have lowerSign : (0 : ℝ) ≤ band.lower := by exact_mod_cast lowerNonnegative
  have upperSign : (0 : ℝ) ≤ band.upper := by exact_mod_cast upperNonnegative
  have lower : (band.lower : ℝ) ^ 2 ≤ length ^ 2 := by
    rw [squared]
    exact_mod_cast bounds.1
  have upper : length ^ 2 ≤ (band.upper : ℝ) ^ 2 := by
    rw [squared]
    exact_mod_cast bounds.2
  exact ⟨(sq_le_sq₀ lowerSign nonnegative).1 lower, (sq_le_sq₀ nonnegative upperSign).1 upper⟩

/-- The station band uses a direct bound on error along this gate. -/
theorem station_contains {band : Band} {length error : ℝ} {fraction radius : ℚ}
    (lengthBounds : band.Contains length) (nonnegative : 0 ≤ fraction)
    (errorBounds : -(radius : ℝ) ≤ error ∧ error ≤ (radius : ℝ)) :
    (station band fraction radius).Contains (length * (fraction : ℝ) + error) := by
  have sign : (0 : ℝ) ≤ fraction := by exact_mod_cast nonnegative
  have lower := mul_le_mul_of_nonneg_right lengthBounds.1 sign
  have upper := mul_le_mul_of_nonneg_right lengthBounds.2 sign
  simp only [Band.Contains, station, Rat.cast_sub, Rat.cast_mul, Rat.cast_add]
  exact ⟨by linarith [errorBounds.1], add_le_add upper errorBounds.2⟩

theorem Band.sub_contains {left right : Band} {a b : ℝ} (ha : left.Contains a) (hb : right.Contains b) :
    (left.sub right).Contains (a - b) := by
  simpa only [Band.Contains, Band.sub, Rat.cast_sub] using
    And.intro (sub_le_sub ha.1 hb.2) (sub_le_sub ha.2 hb.1)

theorem Band.absolute_contains {band : Band} {x : ℝ} (within : band.Contains x) :
    band.absolute.Contains |x| := by
  simp only [Band.Contains, Band.absolute, Rat.cast_max, Rat.cast_zero, Rat.cast_neg, Rat.cast_abs]
  refine ⟨max_le (abs_nonneg _) (max_le (within.1.trans (le_abs_self _))
    ((neg_le_neg within.2).trans (neg_le_abs _))), abs_le.2 ⟨?_, ?_⟩⟩
  · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans within.1)
  · exact within.2.trans ((le_abs_self _).trans (le_max_right _ _))

theorem Band.normalized_contains {band : Band} {x : ℝ} {scale : ℚ}
    (within : band.Contains x) (positive : 0 < scale) :
    (band.normalized scale).Contains (x / (scale : ℝ)) := by
  have sign : (0 : ℝ) ≤ scale := by exact_mod_cast positive.le
  simpa only [Band.Contains, Band.normalized, Rat.cast_div] using
    And.intro (div_le_div_of_nonneg_right within.1 sign) (div_le_div_of_nonneg_right within.2 sign)

/-- Both absolute errors may depend on the same follow-up station. -/
theorem relativeGain_contains {candidate persistence : Band} {c p : ℝ}
    (candidateInside : candidate.Contains c) (persistenceInside : persistence.Contains p)
    (candidateNonnegative : 0 ≤ candidate.lower) (persistencePositive : 0 < persistence.lower) :
    (relativeGain candidate persistence).Contains (1 - c / p) := by
  have c0 : (0 : ℝ) ≤ candidate.lower := by exact_mod_cast candidateNonnegative
  have p0 : (0 : ℝ) < persistence.lower := by exact_mod_cast persistencePositive
  have pos := p0.trans_le persistenceInside.1
  have lower := (div_le_div_of_nonneg_right candidateInside.1
    (pos.trans_le persistenceInside.2).le).trans
      (div_le_div_of_nonneg_left (c0.trans candidateInside.1) pos persistenceInside.2)
  have upper := (div_le_div_of_nonneg_right candidateInside.2 pos.le).trans
    (div_le_div_of_nonneg_left (c0.trans (candidateInside.1.trans candidateInside.2)) p0 persistenceInside.1)
  simpa only [Band.Contains, relativeGain, Rat.cast_sub, Rat.cast_one, Rat.cast_div] using
    And.intro (sub_le_sub_left upper 1) (sub_le_sub_left lower 1)

def absoluteError (forecast followup : Band) : Band := (forecast.sub followup).absolute

inductive Decision where
  | within
  | adverse
  | openEvidence
  deriving DecidableEq, Repr

def compare (baseline forecast followup : Band) (scale maximum minimum : ℚ) : Decision :=
  let candidate := absoluteError forecast followup
  let persistence := absoluteError baseline followup
  let normalized := candidate.normalized scale
  let gain := relativeGain candidate persistence
  if maximum < normalized.lower ∨ (0 < persistence.lower ∧ gain.upper < minimum) then .adverse
  else if normalized.upper ≤ maximum ∧ 0 < persistence.lower ∧ minimum ≤ gain.lower then .within
  else .openEvidence

theorem comparison_displacement {baseline forecast followup : Band} {before predicted observed : ℝ}
    (hb : baseline.Contains before) (hf : forecast.Contains predicted) (ho : followup.Contains observed) :
    (followup.sub baseline).Contains (observed - before) ∧
      (forecast.sub baseline).Contains (predicted - before) ∧
      ((absoluteError baseline followup).sub (absoluteError forecast followup)).Contains
        (|before - observed| - |predicted - observed|) :=
  ⟨Band.sub_contains ho hb, Band.sub_contains hf hb,
    Band.sub_contains (Band.absolute_contains (Band.sub_contains hb ho))
      (Band.absolute_contains (Band.sub_contains hf ho))⟩

/-- A passing decision guarantees both limits on every admissible common follow-up. -/
theorem compare_within_sound {baseline forecast followup : Band} {before predicted observed : ℝ}
    {scale maximum minimum : ℚ} (hb : baseline.Contains before) (hf : forecast.Contains predicted)
    (ho : followup.Contains observed) (scalePositive : 0 < scale)
    (decision : compare baseline forecast followup scale maximum minimum = .within) :
    |predicted - observed| / (scale : ℝ) ≤ (maximum : ℝ) ∧
      0 < |before - observed| ∧ (minimum : ℝ) ≤ 1 - |predicted - observed| / |before - observed| := by
  let candidate := absoluteError forecast followup
  let persistence := absoluteError baseline followup
  have bounds : (candidate.normalized scale).upper ≤ maximum ∧ 0 < persistence.lower ∧
      minimum ≤ (relativeGain candidate persistence).lower := by
    unfold compare at decision
    dsimp only at decision
    split at decision
    · contradiction
    · split at decision
      · assumption
      · contradiction
  have predictedError : candidate.Contains |predicted - observed| :=
    Band.absolute_contains (Band.sub_contains hf ho)
  have persistenceError : persistence.Contains |before - observed| :=
    Band.absolute_contains (Band.sub_contains hb ho)
  have stable : 0 ≤ candidate.lower := le_max_left _ _
  have positive : (0 : ℝ) < persistence.lower := by exact_mod_cast bounds.2.1
  have high : ((candidate.normalized scale).upper : ℝ) ≤ maximum := by exact_mod_cast bounds.1
  have low : (minimum : ℝ) ≤ (relativeGain candidate persistence).lower := by exact_mod_cast bounds.2.2
  exact ⟨(Band.normalized_contains predictedError scalePositive).2.trans high,
    positive.trans_le persistenceError.1,
    low.trans (relativeGain_contains predictedError persistenceError stable bounds.2.1).1⟩

/-- An adverse report supplies a definite violation of at least one registered limit. -/
theorem compare_adverse_sound {baseline forecast followup : Band} {before predicted observed : ℝ}
    {scale maximum minimum : ℚ} (hb : baseline.Contains before) (hf : forecast.Contains predicted)
    (ho : followup.Contains observed) (scalePositive : 0 < scale)
    (decision : compare baseline forecast followup scale maximum minimum = .adverse) :
    (maximum : ℝ) < |predicted - observed| / (scale : ℝ) ∨
      (0 < |before - observed| ∧ 1 - |predicted - observed| / |before - observed| < (minimum : ℝ)) := by
  let candidate := absoluteError forecast followup
  let persistence := absoluteError baseline followup
  have violation : maximum < (candidate.normalized scale).lower ∨
      (0 < persistence.lower ∧ (relativeGain candidate persistence).upper < minimum) := by
    unfold compare at decision
    dsimp only at decision
    split at decision
    · assumption
    · split at decision <;> contradiction
  have predictedError : candidate.Contains |predicted - observed| :=
    Band.absolute_contains (Band.sub_contains hf ho)
  rcases violation with outside | ⟨persistencePositive, below⟩
  · have high : (maximum : ℝ) < (candidate.normalized scale).lower := by exact_mod_cast outside
    exact .inl (high.trans_le (Band.normalized_contains predictedError scalePositive).1)
  · have persistenceError : persistence.Contains |before - observed| :=
      Band.absolute_contains (Band.sub_contains hb ho)
    have stable : 0 ≤ candidate.lower := le_max_left _ _
    have positive : (0 : ℝ) < persistence.lower := by exact_mod_cast persistencePositive
    have low : ((relativeGain candidate persistence).upper : ℝ) < minimum := by exact_mod_cast below
    exact .inr ⟨positive.trans_le persistenceError.1,
      (relativeGain_contains predictedError persistenceError stable persistencePositive).2.trans_lt low⟩

end GeoLean.RiverFormation.R03.MigrationGate
