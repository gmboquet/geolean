import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-! Closed affine threshold clipping for a forecast slab with conditional signed increments. -/

namespace GeoLean.Numerics.AffineSlewContact

open Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The part of a closed interval on which an affine quantity is at most the level. -/
def clipLE (left right intercept slope level : K) : Set K :=
  if 0 < slope then
    Icc left (min right ((level - intercept) / slope))
  else if slope < 0 then
    Icc (max left ((level - intercept) / slope)) right
  else if intercept ≤ level then
    Icc left right
  else
    ∅

theorem mem_clipLE_iff {left right intercept slope level elapsed : K} :
    elapsed ∈ clipLE left right intercept slope level ↔
      elapsed ∈ Icc left right ∧ intercept + slope * elapsed ≤ level := by
  rcases lt_trichotomy slope 0 with decreasing | zero | increasing
  · have affine : intercept + slope * elapsed ≤ level ↔ (level - intercept) / slope ≤ elapsed := by
      rw [div_le_iff_of_neg' decreasing]
      constructor <;> intro h <;> linarith only [h]
    simp only [clipLE, if_neg (not_lt_of_ge decreasing.le), if_pos decreasing,
      mem_Icc, max_le_iff, affine]
    exact ⟨fun ⟨⟨start, enter⟩, stop⟩ => ⟨⟨start, stop⟩, enter⟩,
      fun ⟨⟨start, stop⟩, enter⟩ => ⟨⟨start, enter⟩, stop⟩⟩
  · subst slope
    by_cases below : intercept ≤ level <;> simp [clipLE, below]
  · have affine : intercept + slope * elapsed ≤ level ↔ elapsed ≤ (level - intercept) / slope := by
      rw [le_div_iff₀' increasing]
      constructor <;> intro h <;> linarith only [h]
    simp only [clipLE, if_pos increasing, mem_Icc, le_min_iff, affine, and_assoc]

/-- A collapsed closed span retains its endpoint exactly when it satisfies the constraint. -/
theorem clipLE_singleton (edge intercept slope level : K) :
    clipLE edge edge intercept slope level =
      if intercept + slope * edge ≤ level then {edge} else ∅ := by
  ext elapsed
  by_cases admissible : intercept + slope * edge ≤ level
  · simp only [mem_clipLE_iff, Icc_self, mem_singleton_iff, if_pos admissible]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, admissible⟩
  · simp only [mem_clipLE_iff, Icc_self, mem_singleton_iff, if_neg admissible, mem_empty_iff_false]
    constructor
    · rintro ⟨rfl, h⟩
      exact admissible h
    · exact False.elim

/-- Elapsed support where the lower and upper affine envelopes bracket the level. -/
def contactRegion (duration initialLo initialHi slopeLo slopeHi level : K) : Set K :=
  clipLE 0 duration initialLo slopeLo level ∩ clipLE 0 duration (-initialHi) (-slopeHi) (-level)

theorem mem_contactRegion_iff {duration initialLo initialHi slopeLo slopeHi level elapsed : K} :
    elapsed ∈ contactRegion duration initialLo initialHi slopeLo slopeHi level ↔
      elapsed ∈ Icc 0 duration ∧
      initialLo + slopeLo * elapsed ≤ level ∧ level ≤ initialHi + slopeHi * elapsed := by
  simp only [contactRegion, mem_inter_iff, mem_clipLE_iff]
  constructor
  · rintro ⟨⟨inside, lower⟩, ⟨_, upper⟩⟩
    exact ⟨inside, lower, by linarith only [upper]⟩
  · rintro ⟨inside, lower, upper⟩
    exact ⟨⟨inside, lower⟩, ⟨inside, by linarith only [upper]⟩⟩

/-- An actual equality from a conditionally enclosed point lies in the projection. -/
theorem threshold_contact_mem {duration initialLo initialHi slopeLo slopeHi level elapsed start value : K}
    (inside : elapsed ∈ Icc 0 duration) (opening : start ∈ Icc initialLo initialHi)
    (increment : elapsed * slopeLo ≤ value - start ∧ value - start ≤ elapsed * slopeHi)
    (threshold : value = level) :
    elapsed ∈ contactRegion duration initialLo initialHi slopeLo slopeHi level := by
  rw [threshold] at increment
  have lower : slopeLo * elapsed ≤ level - start := by
    simpa only [mul_comm elapsed slopeLo] using increment.1
  have upper : level - start ≤ slopeHi * elapsed := by
    simpa only [mul_comm elapsed slopeHi] using increment.2
  exact mem_contactRegion_iff.mpr
    ⟨inside, by linarith only [opening.1, lower], by linarith only [opening.2, upper]⟩

theorem trajectory_contacts_subset (q : K → K)
    {duration initialLo initialHi slopeLo slopeHi level : K}
    (opening : q 0 ∈ Icc initialLo initialHi)
    (increment : ∀ elapsed ∈ Icc 0 duration,
      elapsed * slopeLo ≤ q elapsed - q 0 ∧ q elapsed - q 0 ≤ elapsed * slopeHi) :
    {elapsed | elapsed ∈ Icc 0 duration ∧ q elapsed = level} ⊆
      contactRegion duration initialLo initialHi slopeLo slopeHi level := by
  intro elapsed contact
  exact threshold_contact_mem contact.1 opening (increment elapsed contact.1) contact.2

/-- Transfer a closed elapsed-time band to the same clock with an exact origin. -/
theorem clock_shift_mem_Icc_iff (origin left right elapsed : K) :
    origin + elapsed ∈ Icc (origin + left) (origin + right) ↔ elapsed ∈ Icc left right := by
  simp only [mem_Icc, add_le_add_iff_left]

/-- A fixed threshold selected from an interval gives separate lower and upper gates. -/
def bandContactRegion (duration initialLo initialHi slopeLo slopeHi thresholdLo thresholdHi : K) : Set K :=
  clipLE 0 duration initialLo slopeLo thresholdHi ∩
    clipLE 0 duration (-initialHi) (-slopeHi) (-thresholdLo)

theorem mem_bandContactRegion_iff
    {duration initialLo initialHi slopeLo slopeHi thresholdLo thresholdHi elapsed : K} :
    elapsed ∈ bandContactRegion duration initialLo initialHi slopeLo slopeHi thresholdLo thresholdHi ↔
      elapsed ∈ Icc 0 duration ∧
      initialLo + slopeLo * elapsed ≤ thresholdHi ∧ thresholdLo ≤ initialHi + slopeHi * elapsed := by
  simp only [bandContactRegion, mem_inter_iff, mem_clipLE_iff]
  constructor
  · rintro ⟨⟨inside, lower⟩, ⟨_, upper⟩⟩
    exact ⟨inside, lower, by linarith only [upper]⟩
  · rintro ⟨inside, lower, upper⟩
    exact ⟨⟨inside, lower⟩, ⟨inside, by linarith only [upper]⟩⟩

theorem threshold_band_contact_mem
    {duration initialLo initialHi slopeLo slopeHi thresholdLo thresholdHi level elapsed start value : K}
    (inside : elapsed ∈ Icc 0 duration) (opening : start ∈ Icc initialLo initialHi)
    (increment : elapsed * slopeLo ≤ value - start ∧ value - start ≤ elapsed * slopeHi)
    (levelInside : level ∈ Icc thresholdLo thresholdHi)
    (hit : value = level) :
    elapsed ∈ bandContactRegion duration initialLo initialHi slopeLo slopeHi thresholdLo thresholdHi := by
  obtain ⟨_, lower, upper⟩ :=
    mem_contactRegion_iff.mp (threshold_contact_mem inside opening increment hit)
  exact mem_bandContactRegion_iff.mpr
    ⟨inside, lower.trans levelInside.2, levelInside.1.trans upper⟩

/-- One actual common offset is enclosed using the extreme translated endpoints. -/
theorem uncertain_clock_shift_mem_Icc
    {origin left right elapsed offsetLo offsetHi offset : K}
    (localTime : elapsed ∈ Icc left right)
    (clockBound : offset ∈ Icc offsetLo offsetHi) :
    origin + elapsed + offset ∈ Icc (origin + left + offsetLo) (origin + right + offsetHi) :=
  ⟨add_le_add (add_le_add_left localTime.1 origin) clockBound.1,
    add_le_add (add_le_add_left localTime.2 origin) clockBound.2⟩

end GeoLean.Numerics.AffineSlewContact
