import Mathlib

/-!
# Bounded occupancy-transition durations

Reusable exact-rational definitions for a per-scan occupancy update model.
`roundedDuration` deliberately puts the ceiling around the complete
`distance / update * tDps` product.  It is not a theorem about OctoMap, a
particular signed sensor-update convention, or a mapping implementation.

The source-specific sign and workflow caveats are in
`Gehrung2017OccupancyDurations.lean`.
-/

namespace GeoLean.ComputationalGeoscience.OccupancyDurations

/-- Duration per scan, in seconds, from rotation frequency in hertz. -/
def scanDuration (rotationFrequency : ℚ) : ℚ := 1 / rotationFrequency

/-- The unrounded product whose ceiling gives a transition duration. -/
def continuousDuration (distance update tDps : ℚ) : ℚ :=
  distance / update * tDps

/-- Ceiling around the full ratio-times-scan-duration product. -/
def roundedDuration (distance update tDps : ℚ) : ℚ :=
  (Int.ceil (continuousDuration distance update tDps) : ℚ)

/-- Occupancy parameters in dimensionless log-odd units and seconds per scan. -/
structure Parameters where
  tDps : ℚ
  lMin : ℚ
  lMax : ℚ
  lOcc : ℚ
  lFree : ℚ

/-- Direct positive-time domain for the four signed source formulas. -/
def PositiveDomain (p : Parameters) : Prop :=
  0 < p.tDps ∧ p.lMin < 0 ∧ 0 < p.lMax ∧ 0 < p.lOcc ∧ p.lFree < 0

/-- The two different transitions that a source may both call `t_init`. -/
inductive InitialTransition where
  | zeroToOccupied
  | zeroToFree
  deriving DecidableEq

/-- Equation-(1) shape: zero knowledge to the occupied upper clamp. -/
def zeroToOccupiedDuration (p : Parameters) : ℚ :=
  roundedDuration p.lMax p.lOcc p.tDps

/-- Equation-(2) shape: zero knowledge to the free lower clamp.
The signed denominator is retained exactly. -/
def zeroToFreeDuration (p : Parameters) : ℚ :=
  roundedDuration p.lMin p.lFree p.tDps

/-- Dispatch on the two distinct initial transitions; no single shared formula
is imposed on both meanings of `t_init`. -/
def initialDuration (transition : InitialTransition) (p : Parameters) : ℚ :=
  match transition with
  | .zeroToOccupied => zeroToOccupiedDuration p
  | .zeroToFree => zeroToFreeDuration p

/-- Equation-(3) shape: free lower clamp to occupied upper clamp. -/
def backgroundDuration (p : Parameters) : ℚ :=
  roundedDuration (p.lMax - p.lMin) p.lOcc p.tDps

/-- Equation-(4) shape: occupied upper clamp to free lower clamp.
The explicit negation of the signed free update is retained exactly. -/
def mobileDuration (p : Parameters) : ℚ :=
  roundedDuration (p.lMax - p.lMin) (-p.lFree) p.tDps

/-- The four durations in the source table's logical transition order. -/
@[ext] structure Durations where
  zeroToFree : ℚ
  zeroToOccupied : ℚ
  freeToOccupied : ℚ
  occupiedToFree : ℚ

/-- Evaluate both initial transitions and both clamp-to-clamp transitions. -/
def durations (p : Parameters) : Durations :=
  { zeroToFree := zeroToFreeDuration p
    zeroToOccupied := zeroToOccupiedDuration p
    freeToOccupied := backgroundDuration p
    occupiedToFree := mobileDuration p }

/-- The four products before applying the printed ceilings.  Keeping this
separate prevents unrounded decimal table entries from being confused with
literal ceiling outputs. -/
def unroundedDurations (p : Parameters) : Durations :=
  { zeroToFree := continuousDuration p.lMin p.lFree p.tDps
    zeroToOccupied := continuousDuration p.lMax p.lOcc p.tDps
    freeToOccupied := continuousDuration (p.lMax - p.lMin) p.lOcc p.tDps
    occupiedToFree := continuousDuration (p.lMax - p.lMin) (-p.lFree) p.tDps }

theorem initialTransition_zeroToOccupied_ne_zeroToFree :
    InitialTransition.zeroToOccupied ≠ InitialTransition.zeroToFree := by
  intro h
  cases h

@[simp] theorem initialDuration_zeroToOccupied (p : Parameters) :
    initialDuration .zeroToOccupied p = zeroToOccupiedDuration p := rfl

@[simp] theorem initialDuration_zeroToFree (p : Parameters) :
    initialDuration .zeroToFree p = zeroToFreeDuration p := rfl

theorem continuousDuration_nonneg {distance update tDps : ℚ}
    (hDistance : 0 ≤ distance) (hUpdate : 0 < update) (htDps : 0 ≤ tDps) :
    0 ≤ continuousDuration distance update tDps :=
  mul_nonneg (div_nonneg hDistance hUpdate.le) htDps

theorem roundedDuration_nonneg {distance update tDps : ℚ}
    (hDistance : 0 ≤ distance) (hUpdate : 0 < update) (htDps : 0 ≤ tDps) :
    0 ≤ roundedDuration distance update tDps :=
  (continuousDuration_nonneg hDistance hUpdate htDps).trans (Int.le_ceil _)

/-- Elementary lower ceiling bound, before rounding. -/
theorem continuousDuration_le_roundedDuration (distance update tDps : ℚ) :
    continuousDuration distance update tDps ≤ roundedDuration distance update tDps :=
  Int.le_ceil _

/-- Elementary strict upper ceiling bound, before rounding. -/
theorem roundedDuration_lt_continuousDuration_add_one (distance update tDps : ℚ) :
    roundedDuration distance update tDps < continuousDuration distance update tDps + 1 :=
  Int.ceil_lt_add_one _

/-- The rounded duration is monotone in nonnegative log-odd distance for a
fixed positive update and nonnegative scan duration. -/
theorem roundedDuration_mono_distance {distance₁ distance₂ update tDps : ℚ}
    (hDistance : distance₁ ≤ distance₂) (hUpdate : 0 < update) (htDps : 0 ≤ tDps) :
    roundedDuration distance₁ update tDps ≤ roundedDuration distance₂ update tDps := by
  have hContinuous : continuousDuration distance₁ update tDps ≤
      continuousDuration distance₂ update tDps :=
    mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hUpdate).2 hDistance) htDps
  unfold roundedDuration
  exact_mod_cast Int.ceil_mono hContinuous

theorem zeroToFreeDuration_eq_magnitude (p : Parameters) :
    zeroToFreeDuration p = roundedDuration (-p.lMin) (-p.lFree) p.tDps := by
  unfold zeroToFreeDuration roundedDuration continuousDuration
  have hRatio : p.lMin / p.lFree = -p.lMin / -p.lFree := by ring
  rw [hRatio]

theorem span_pos {p : Parameters} (h : PositiveDomain p) : 0 < p.lMax - p.lMin := by
  have hMin := h.2.1
  have hMax := h.2.2.1
  linarith

theorem neg_lFree_pos {p : Parameters} (h : PositiveDomain p) : 0 < -p.lFree :=
  neg_pos.mpr h.2.2.2.2

theorem zeroToOccupiedDuration_nonneg {p : Parameters} (h : PositiveDomain p) :
    0 ≤ zeroToOccupiedDuration p :=
  roundedDuration_nonneg h.2.2.1.le h.2.2.2.1 h.1.le

theorem zeroToFreeDuration_nonneg {p : Parameters} (h : PositiveDomain p) :
    0 ≤ zeroToFreeDuration p := by
  rw [zeroToFreeDuration_eq_magnitude]
  exact roundedDuration_nonneg (neg_nonneg.mpr h.2.1.le) (neg_lFree_pos h) h.1.le

theorem initialDuration_nonneg {p : Parameters} (h : PositiveDomain p)
    (transition : InitialTransition) : 0 ≤ initialDuration transition p := by
  cases transition with
  | zeroToOccupied => exact zeroToOccupiedDuration_nonneg h
  | zeroToFree => exact zeroToFreeDuration_nonneg h

theorem backgroundDuration_nonneg {p : Parameters} (h : PositiveDomain p) :
    0 ≤ backgroundDuration p :=
  roundedDuration_nonneg (span_pos h).le h.2.2.2.1 h.1.le

theorem mobileDuration_nonneg {p : Parameters} (h : PositiveDomain p) :
    0 ≤ mobileDuration p :=
  roundedDuration_nonneg (span_pos h).le (neg_lFree_pos h) h.1.le

/-- Starting at zero knowledge cannot take longer than crossing the full clamp
interval under the same positive occupied update. -/
theorem zeroToOccupiedDuration_le_backgroundDuration {p : Parameters}
    (h : PositiveDomain p) : zeroToOccupiedDuration p ≤ backgroundDuration p := by
  apply roundedDuration_mono_distance _ h.2.2.2.1 h.1.le
  have hMin := h.2.1
  linarith

/-- Starting at zero knowledge cannot take longer than crossing the full clamp
interval under the same negative free update. -/
theorem zeroToFreeDuration_le_mobileDuration {p : Parameters}
    (h : PositiveDomain p) : zeroToFreeDuration p ≤ mobileDuration p := by
  rw [zeroToFreeDuration_eq_magnitude]
  apply roundedDuration_mono_distance _ (neg_lFree_pos h) h.1.le
  have hMin := h.2.1
  have hMax := h.2.2.1
  linarith

end GeoLean.ComputationalGeoscience.OccupancyDurations
