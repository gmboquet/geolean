import GeoLean.Historical.IdentificationSource

/-! Set and point warrants for the original two-world observational profile.
The checked intervals and separation of source roles are model premises.
The resulting guarantees are statements about the registered model worlds. -/
namespace GeoLean.Historical.IdentificationWarrant

open GeoLean.Wire GeoLean.Wire.Fields
open IdentificationSource

def Contains (interval : Interval) (value : ℚ) : Prop :=
  interval.lower ≤ value ∧ value ≤ interval.upper

def CommonReading (predicted observed : Interval) : Prop :=
  ∃ value, Contains predicted value ∧ Contains observed value

theorem common_reading_iff {predicted observed : Interval}
    (predictionOrder : predicted.lower ≤ predicted.upper)
    (observationOrder : observed.lower ≤ observed.upper) :
    overlap predicted observed = true ↔ CommonReading predicted observed := by
  change (decide (predicted.lower ≤ observed.upper) &&
    decide (observed.lower ≤ predicted.upper)) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨left, right⟩
    exact ⟨max predicted.lower observed.lower,
      ⟨le_max_left .., max_le predictionOrder right⟩,
      ⟨le_max_right .., max_le left observationOrder⟩⟩
  · rintro ⟨value, pred, obs⟩
    exact ⟨pred.1.trans obs.2, obs.1.trans pred.2⟩

def ScopeValid (packet : Packet) : Prop :=
  packet.climate.id ≠ packet.preservation.id ∧
  packet.temperature.sourceDigest ≠ packet.biological.sourceDigest ∧
  packet.temperature.sourceDigest ∉ packet.historical.baselineSources ∧
  packet.biological.sourceDigest ∉ packet.historical.baselineSources ∧
  packet.temperature.observed.lower ≤ packet.temperature.observed.upper ∧
  packet.biological.observed.lower ≤ packet.biological.observed.upper ∧
  packet.climate.temperaturePrediction.lower ≤ packet.climate.temperaturePrediction.upper ∧
  packet.preservation.temperaturePrediction.lower ≤ packet.preservation.temperaturePrediction.upper ∧
  packet.climate.biologicalPrediction.lower ≤ packet.climate.biologicalPrediction.upper ∧
  packet.preservation.biologicalPrediction.lower ≤ packet.preservation.biologicalPrediction.upper

instance (packet : Packet) : Decidable (ScopeValid packet) := by
  unfold ScopeValid
  infer_instance

def Compatible (packet : Packet) (world : World) : Prop :=
  baselineCompatible packet.historical world = true ∧
  CommonReading world.temperaturePrediction packet.temperature.observed ∧
  CommonReading world.biologicalPrediction packet.biological.observed

def assess (packet : Packet) (world : World) : WorldResult :=
  world.result packet.historical packet.temperature packet.biological

private theorem retained_iff {packet : Packet} {world : World}
    (temperature : world.temperaturePrediction.lower ≤ world.temperaturePrediction.upper)
    (temperatureObserved : packet.temperature.observed.lower ≤ packet.temperature.observed.upper)
    (biological : world.biologicalPrediction.lower ≤ world.biologicalPrediction.upper)
    (biologicalObserved : packet.biological.observed.lower ≤ packet.biological.observed.upper) :
    (assess packet world).retained = true ↔ Compatible packet world := by
  simp only [Compatible, assess, World.result, Bool.and_eq_true, and_assoc,
    common_reading_iff temperature temperatureObserved, common_reading_iff biological biologicalObserved]

def SupportedValue (first second : WorldResult) (value : ℚ) : Prop :=
  (first.retained = true ∧ value = first.target) ∨
  (second.retained = true ∧ value = second.target)

structure PointWarrant (first second : WorldResult) (value : ℚ) : Prop where
  realized : SupportedValue first second value
  unique : ∀ other, SupportedValue first second other → other = value

def TargetWarrant (first second : WorldResult) (claim : Claim) : Prop :=
  match claim.targetIdentification, claim.targetEnclosure with
  | .emptyWorldClass, none => ¬ ∃ value, SupportedValue first second value
  | .pointModelConditional, some enclosure =>
    enclosure.lower = enclosure.upper ∧ PointWarrant first second enclosure.lower
  | .setModelConditional, some enclosure =>
    enclosure.lower < enclosure.upper ∧
    SupportedValue first second enclosure.lower ∧ SupportedValue first second enclosure.upper ∧
    ∀ value, SupportedValue first second value → Contains enclosure value
  | _, _ => False

theorem computed_target_warrant (packet : Packet) (first second : WorldResult) :
    TargetWarrant first second (computedClaim packet first second) := by
  by_cases left : first.retained = true <;> by_cases right : second.retained = true
  · by_cases equal : first.target = second.target
    · simp [TargetWarrant, computedClaim, targetEnclosure, left, right, equal]
      exact ⟨Or.inl ⟨left, equal.symm⟩, by simp [SupportedValue, equal, left, right]⟩
    · rcases lt_or_gt_of_ne equal with order | order
      · have distinct : first.target ≠ second.target := ne_of_lt order
        simp only [TargetWarrant, computedClaim, targetEnclosure, left, right, ↓reduceIte,
          min_eq_left order.le, max_eq_right order.le, distinct]
        refine ⟨order, Or.inl ⟨left, rfl⟩, Or.inr ⟨right, rfl⟩, ?_⟩
        rintro value (⟨_, rfl⟩ | ⟨_, rfl⟩)
        · exact ⟨le_rfl, order.le⟩
        · exact ⟨order.le, le_rfl⟩
      · have distinct : second.target ≠ first.target := ne_of_lt order
        simp only [TargetWarrant, computedClaim, targetEnclosure, left, right, ↓reduceIte,
          min_eq_right order.le, max_eq_left order.le, distinct]
        refine ⟨order, Or.inr ⟨right, rfl⟩, Or.inl ⟨left, rfl⟩, ?_⟩
        rintro value (⟨_, rfl⟩ | ⟨_, rfl⟩)
        · exact ⟨order.le, le_rfl⟩
        · exact ⟨le_rfl, order.le⟩
  · simp [TargetWarrant, computedClaim, targetEnclosure, left, right]
    exact ⟨Or.inl ⟨left, rfl⟩, by simp [SupportedValue, right]⟩
  · simp [TargetWarrant, computedClaim, targetEnclosure, left, right]
    exact ⟨Or.inr ⟨right, rfl⟩, by simp [SupportedValue, left]⟩
  · simp [TargetWarrant, computedClaim, targetEnclosure, SupportedValue, left, right]

def IdentifiedValues (packet : Packet) (value : ℚ) : Prop :=
  (Compatible packet packet.climate ∧ value = packet.climate.target) ∨
  (Compatible packet packet.preservation ∧ value = packet.preservation.target)

structure Consequences (packet : Packet) : Prop where
  sourceRoles : ScopeValid packet
  baselineLikelihoodEqual : packet.climate.baselineLikelihood = packet.preservation.baselineLikelihood
  baselineCompatible : IdentificationSource.baselineCompatible packet.historical packet.climate = true ∧
    IdentificationSource.baselineCompatible packet.historical packet.preservation = true
  firstRetained : packet.climate.id ∈ packet.claim.retainedWorlds ↔ Compatible packet packet.climate
  secondRetained : packet.preservation.id ∈ packet.claim.retainedWorlds ↔ Compatible packet packet.preservation
  identifiedValues : ∀ value, SupportedValue (assess packet packet.climate)
    (assess packet packet.preservation) value ↔ IdentifiedValues packet value
  target : TargetWarrant (assess packet packet.climate) (assess packet packet.preservation) packet.claim
  bothAbstain : Compatible packet packet.climate → Compatible packet packet.preservation →
    packet.claim.mechanismSelection = .abstain

theorem packet_sound {packet : Packet} (numeric : packet.Valid) (scope : ScopeValid packet) :
    Consequences packet := by
  obtain ⟨_, _, likelihood, _, baseline, claim⟩ := numeric
  have sourceScope := scope
  obtain ⟨distinct, _, _, _, temperature, biological, firstTemp, secondTemp, firstBio, secondBio⟩ := scope
  have first := retained_iff firstTemp temperature firstBio biological
  have second := retained_iff secondTemp temperature secondBio biological
  change packet.claim = computedClaim packet (assess packet packet.climate) (assess packet packet.preservation) at claim
  have firstId : (assess packet packet.climate).id = packet.climate.id := rfl
  have secondId : (assess packet packet.preservation).id = packet.preservation.id := rfl
  have initial : baselineCompatible packet.historical packet.climate = true ∧
      baselineCompatible packet.historical packet.preservation = true := by
    simpa [replayResult, World.result, Bool.and_eq_true] using baseline
  refine ⟨sourceScope, likelihood, initial, ?_, ?_, ?_, claim.symm ▸ computed_target_warrant packet _ _, ?_⟩
  · rw [claim, ← first]
    by_cases left : (assess packet packet.climate).retained = true <;>
      by_cases right : (assess packet packet.preservation).retained = true <;>
      simp [computedClaim, retainedIds, left, right, firstId, secondId, distinct]
  · rw [claim, ← second]
    by_cases left : (assess packet packet.climate).retained = true <;>
      by_cases right : (assess packet packet.preservation).retained = true <;>
      simp [computedClaim, retainedIds, left, right, firstId, secondId, distinct.symm]
  · intro value
    have leftTarget : (assess packet packet.climate).target = packet.climate.target := rfl
    have rightTarget : (assess packet packet.preservation).target = packet.preservation.target := rfl
    simp only [SupportedValue, IdentifiedValues, first, second, leftTarget, rightTarget]
  · intro left right
    rw [claim]
    simp [computedClaim, retainedIds, retainedMechanisms, first.mpr left, second.mpr right]

/-- Initially compatible worlds can be excluded only by an incompatible
reading on one of the two registered distinguishing instruments. -/
theorem Consequences.excluded_has_conflict {packet : Packet} (checked : Consequences packet)
    {world : World} (registered : world = packet.climate ∨ world = packet.preservation)
    (excluded : world.id ∉ packet.claim.retainedWorlds) :
    ¬ CommonReading world.temperaturePrediction packet.temperature.observed ∨
    ¬ CommonReading world.biologicalPrediction packet.biological.observed := by
  classical
  have ⟨initial, compatible⟩ : IdentificationSource.baselineCompatible packet.historical world = true ∧
      ¬ Compatible packet world := by
    rcases registered with rfl | rfl
    · exact ⟨checked.baselineCompatible.1, fun h => excluded (checked.firstRetained.mpr h)⟩
    · exact ⟨checked.baselineCompatible.2, fun h => excluded (checked.secondRetained.mpr h)⟩
  exact not_and_or.mp fun agreement => compatible ⟨initial, agreement.1, agreement.2⟩

def decodeScopedPacket (value : Value) : Option Packet := do
  let packet ← decodePacket value
  if packet.Valid ∧ ScopeValid packet then some packet else none

def replay (original : List UInt8) (limits : Limits) : Option Packet :=
  Fields.decodeBytes decodeScopedPacket original limits

theorem replay_sound {original : List UInt8} {limits : Limits} {packet : Packet}
    (replayed : replay original limits = some packet) :
    (∃ source, Grammar.ByteDocument original source ∧ Grammar.Admissible limits original source ∧
      decodePacket source = some packet) ∧ Consequences packet := by
  obtain ⟨source, grammar, bounds, parsed⟩ := Fields.decodeBytes_sound replayed
  unfold decodeScopedPacket at parsed
  obtain ⟨candidate, decoded, remaining⟩ := Option.bind_eq_some_iff.mp parsed
  split at remaining
  next valid =>
    cases Option.some.inj remaining
    exact ⟨⟨source, grammar, bounds, decoded⟩, packet_sound valid.1 valid.2⟩
  next => contradiction

#print axioms common_reading_iff
#print axioms computed_target_warrant
#print axioms packet_sound
#print axioms Consequences.excluded_has_conflict
#print axioms replay_sound

end GeoLean.Historical.IdentificationWarrant
