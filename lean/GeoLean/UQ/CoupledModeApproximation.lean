import GeoLean.UQ.CalibratedPosteriorBounds

/-! A separately warranted numerical estimate can tighten a mass enclosure
for the same event of the same joint law. -/
namespace GeoLean.UQ.CoupledModeApproximation

open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains MassBound meetBand probability_encloses)
open CalibratedPosteriorMixture (probability)

structure Estimate where
  value : ℚ
  radius : ℚ
  deriving DecidableEq

def Estimate.band (estimate : Estimate) : Band :=
  (max 0 (estimate.value - estimate.radius), estimate.value + estimate.radius)

def Estimate.Warranted (estimate : Estimate) (mass : ℝ) : Prop :=
  |mass - (estimate.value : ℝ)| ≤ (estimate.radius : ℝ)

theorem Estimate.mass_bound {estimate : Estimate} {mass : ℝ} (nonnegative : 0 ≤ mass)
    (proved : estimate.Warranted mass) : MassBound estimate.band mass := by
  obtain ⟨lower, upper⟩ := abs_le.mp proved
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · simp only [Estimate.band, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, max_le_iff]
    exact ⟨nonnegative, by linarith only [lower]⟩
  · simp only [Estimate.band, Rat.cast_add]
    linarith only [upper]

theorem Estimate.radius_nonnegative {estimate : Estimate} {mass : ℝ} (proved : estimate.Warranted mass) :
    0 ≤ estimate.radius := by
  have radius := (abs_nonneg (mass - (estimate.value : ℝ))).trans proved
  exact_mod_cast radius

structure MassPair where
  event : Band
  other : Band
  deriving DecidableEq

def MassPair.Valid (bands : MassPair) : Prop :=
  0 ≤ bands.event.1 ∧ bands.event.1 ≤ bands.event.2 ∧
    0 ≤ bands.other.1 ∧ bands.other.1 ≤ bands.other.2

instance (bands : MassPair) : Decidable bands.Valid := by
  unfold MassPair.Valid
  infer_instance

def MassPair.Bounds (bands : MassPair) (event other : ℝ) : Prop :=
  MassBound bands.event event ∧ MassBound bands.other other

theorem MassPair.Bounds.valid {bands : MassPair} {event other : ℝ}
    (holds : bands.Bounds event other) : bands.Valid := by
  refine ⟨holds.1.nonnegative, ?_, holds.2.nonnegative, ?_⟩
  · exact_mod_cast holds.1.lower.trans holds.1.upper
  · exact_mod_cast holds.2.lower.trans holds.2.upper

def MassPair.total (bands : MassPair) : Band :=
  (bands.event.1 + bands.other.1, bands.event.2 + bands.other.2)

theorem MassPair.Bounds.total {bands : MassPair} {event other : ℝ}
    (holds : bands.Bounds event other) : MassBound bands.total (event + other) :=
  ⟨add_nonneg holds.1.nonnegative holds.2.nonnegative,
    by simpa only [MassPair.total, Rat.cast_add] using add_le_add holds.1.lower holds.2.lower,
    by simpa only [MassPair.total, Rat.cast_add] using add_le_add holds.1.upper holds.2.upper⟩

structure Approximation where
  event : Estimate
  other : Estimate
  deriving DecidableEq

def Approximation.tighten (approximation : Approximation) (original : MassPair) : MassPair :=
  ⟨meetBand original.event approximation.event.band, meetBand original.other approximation.other.band⟩

theorem Approximation.tighten_sound {approximation : Approximation} {original : MassPair} {event other : ℝ}
    (originalBounds : original.Bounds event other)
    (eventWarrant : approximation.event.Warranted event) (otherWarrant : approximation.other.Warranted other) :
    (approximation.tighten original).Bounds event other := by
  have eventNonnegative := (show (0 : ℝ) ≤ (original.event.1 : ℝ) by
    exact_mod_cast originalBounds.1.nonnegative).trans originalBounds.1.lower
  have otherNonnegative := (show (0 : ℝ) ≤ (original.other.1 : ℝ) by
    exact_mod_cast originalBounds.2.nonnegative).trans originalBounds.2.lower
  exact ⟨originalBounds.1.meet (Estimate.mass_bound eventNonnegative eventWarrant),
    originalBounds.2.meet (Estimate.mass_bound otherNonnegative otherWarrant)⟩

inductive Status where
  | zeroEvidence
  | normalizerUnresolved
  | conditional (probability : Band)
  deriving DecidableEq, Repr

def MassPair.status (bands : MassPair) : Status :=
  if 0 < bands.total.1 then .conditional (probability bands.event bands.other)
  else if bands.total.2 = 0 then .zeroEvidence else .normalizerUnresolved

structure Projection where
  tightened : MassPair
  status : Status
  deriving DecidableEq

def replay (original : MassPair) (approximation : Approximation) : Option Projection :=
  let tightened := approximation.tighten original
  if original.Valid ∧ 0 ≤ approximation.event.radius ∧ 0 ≤ approximation.other.radius ∧ tightened.Valid then
    some ⟨tightened, tightened.status⟩
  else none

def Projection.Sound (projection : Projection) (event other : ℝ) : Prop :=
  projection.tightened.Bounds event other ∧
    match projection.status with
    | .conditional probability => 0 < event + other ∧ Contains probability (event / (event + other))
    | .zeroEvidence => event + other = 0
    | .normalizerUnresolved => projection.tightened.total.1 = 0 ∧ 0 < projection.tightened.total.2

theorem replay_sound {original : MassPair} {approximation : Approximation} {event other : ℝ}
    (originalBounds : original.Bounds event other)
    (eventWarrant : approximation.event.Warranted event) (otherWarrant : approximation.other.Warranted other) :
    ∃ projection, replay original approximation = some projection ∧ projection.Sound event other := by
  let joined := approximation.tighten original
  have narrowed := Approximation.tighten_sound originalBounds eventWarrant otherWarrant
  have normalizer := narrowed.total
  have valid : original.Valid ∧ 0 ≤ approximation.event.radius ∧ 0 ≤ approximation.other.radius ∧ joined.Valid :=
    ⟨originalBounds.valid, Estimate.radius_nonnegative eventWarrant, Estimate.radius_nonnegative otherWarrant,
      narrowed.valid⟩
  refine ⟨⟨joined, joined.status⟩, by simp only [replay, if_pos valid, joined], narrowed, ?_⟩
  change (match joined.status with
    | .conditional probability => 0 < event + other ∧ Contains probability (event / (event + other))
    | .zeroEvidence => event + other = 0
    | .normalizerUnresolved => joined.total.1 = 0 ∧ 0 < joined.total.2)
  by_cases positive : 0 < joined.total.1
  · simp only [MassPair.status, if_pos positive]
    have actual := normalizer.positive_of_lower positive
    exact ⟨actual, probability_encloses narrowed.1 narrowed.2 actual⟩
  · by_cases zero : joined.total.2 = 0
    · simp only [MassPair.status, if_neg positive, if_pos zero]
      exact normalizer.zero_of_upper zero
    · simp only [MassPair.status, if_neg positive, if_neg zero]
      have lowerZero : joined.total.1 = 0 := le_antisymm (le_of_not_gt positive) normalizer.nonnegative
      have rounded : (joined.total.1 : ℝ) ≤ joined.total.2 := normalizer.lower.trans normalizer.upper
      have exact : joined.total.1 ≤ joined.total.2 := by exact_mod_cast rounded
      exact ⟨lowerZero, lt_of_le_of_ne (lowerZero ▸ exact) (Ne.symm zero)⟩

#print axioms Estimate.mass_bound
#print axioms Approximation.tighten_sound
#print axioms replay_sound

end GeoLean.UQ.CoupledModeApproximation
