import GeoLean.General.TemporalTargetSource
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Original point-to-average composition with a separately approved loss premise. -/
namespace GeoLean.General.TemporalTargetSource

open GeoLean.Wire MeasureTheory

def AverageMatches (instant average : Target) (identify : TargetKey → Option String)
    (requested : TargetKey) (operator : AverageOperator) : Prop :=
  instant.kind = .instantaneousState ∧ average.kind = .averagedState ∧
    instant.axis = average.axis ∧ instant.dimension = average.dimension ∧ instant.scale = average.scale ∧
    identify instant.key = some operator.domain ∧ average.key = requested ∧ average.operator = some operator

private instance (instant average : Target) (identify : TargetKey → Option String)
    (requested : TargetKey) (operator : AverageOperator) :
    Decidable (AverageMatches instant average identify requested operator) := by
  unfold AverageMatches
  infer_instance

/-- The verifier resolves the canonical identity of the original instantaneous
target. The requested average and operator are selected independently. -/
def checkOriginalAverage (instantBytes averageBytes : List UInt8) (limits : Limits)
    (identify : TargetKey → Option String) (requested : TargetKey) (operator : AverageOperator) :
    Option (Target × Target) := do
  let instant ← decodeBytes decodeTarget instantBytes limits
  let average ← decodeBytes decodeTarget averageBytes limits
  if AverageMatches instant average identify requested operator then some (instant, average) else none

theorem checkOriginalAverage_exact {instantBytes averageBytes limits identify requested operator instant average} :
    checkOriginalAverage instantBytes averageBytes limits identify requested operator = some (instant, average) ↔
      decodeBytes decodeTarget instantBytes limits = some instant ∧
      decodeBytes decodeTarget averageBytes limits = some average ∧
      AverageMatches instant average identify requested operator := by
  simp [checkOriginalAverage, Option.bind_eq_some_iff]

theorem Target.instantaneous_realSupport (target : Target) (valid : target.Valid)
    (kind : target.kind = .instantaneousState) :
    target.realSupport = {(target.canonicalSupport.lower : ℝ)} := by
  have required := valid.2.2.2
  rw [kind] at required
  have equalBounds : target.canonicalSupport.lower = target.canonicalSupport.upper := by
    cases axis : target.axis <;> simp [Target.canonicalSupport, axis, ordered, required.2.1]
  rw [target.realSupport_canonical valid.2.2.1]
  simp [Interval.realSupport, ← equalBounds]

noncomputable def Target.pointValue (target : Target) (field : ℝ → ℝ) : ℝ :=
  field (target.canonicalSupport.lower : ℝ)

/-- The independent approval describes the exact map and loss bound for the
original source, window, and interpreted field. -/
abbrev UniformMeanApproval :=
  AverageOperator → TargetKey → TargetKey → ((ℝ → ℝ) → ℝ) → (ℝ → ℝ) → ℝ → Prop

structure UniformMeanEvidence (instant average : Target) (operator : AverageOperator)
    (field : ℝ → ℝ) (loss : ℝ) (approved : UniformMeanApproval) : Prop where
  independent : approved operator instant.key average.key average.uniformCanonicalMean field loss
  integrable : IntegrableOn field average.realSupport
  loss_nonnegative : 0 ≤ loss
  window_bound : ∀ᵐ time ∂(volume.restrict average.realSupport),
    |field time - instant.pointValue field| ≤ loss

private theorem uniformMean_bound (instant average : Target) (field : ℝ → ℝ) (loss : ℝ)
    (valid : average.Valid) (kind : average.kind = .averagedState)
    (integrable : IntegrableOn field average.realSupport)
    (bounded : ∀ᵐ time ∂(volume.restrict average.realSupport), |field time - instant.pointValue field| ≤ loss) :
    |average.uniformCanonicalMean field - instant.pointValue field| ≤ loss := by
  obtain ⟨positive, finite⟩ := average.averaged_realSupport_measure valid kind
  letI : IsFiniteMeasure (volume.restrict average.realSupport) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact finite⟩
  have below : ∀ᵐ time ∂(volume.restrict average.realSupport), instant.pointValue field - loss ≤ field time := by
    filter_upwards [bounded] with time h
    have h := (abs_le.mp h).1
    linarith
  have above : ∀ᵐ time ∂(volume.restrict average.realSupport), field time ≤ instant.pointValue field + loss := by
    filter_upwards [bounded] with time h
    have h := (abs_le.mp h).2
    linarith
  have lower := integral_mono_ae (integrable_const (instant.pointValue field - loss)) integrable below
  have upper := integral_mono_ae integrable (integrable_const (instant.pointValue field + loss)) above
  simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at lower upper
  rw [Target.uniformCanonicalMean, ← div_eq_inv_mul, abs_le]
  constructor
  · have normalized : instant.pointValue field - loss ≤
        (∫ time in average.realSupport, field time) / (volume average.realSupport).toReal :=
      (le_div_iff₀ positive).2 (by simpa only [mul_comm] using lower)
    linarith
  · have normalized : (∫ time in average.realSupport, field time) / (volume average.realSupport).toReal ≤
        instant.pointValue field + loss :=
      (div_le_iff₀ positive).2 (by simpa only [mul_comm] using upper)
    linarith

theorem checkOriginalAverage_uniformMean
    {instantBytes averageBytes limits identify requested operator instant average field loss approved}
    (accepted : checkOriginalAverage instantBytes averageBytes limits identify requested operator = some (instant, average))
    (evidence : UniformMeanEvidence instant average operator field loss approved) :
    instant.realSupport = {(instant.canonicalSupport.lower : ℝ)} ∧
      instant.key ≠ average.key ∧ average.operator = some operator ∧
      approved operator instant.key average.key average.uniformCanonicalMean field loss ∧
      |average.uniformCanonicalMean field - instant.pointValue field| ≤ loss := by
  obtain ⟨sourceBytes, windowBytes, sourceKind, averageKind, _, _, _, _, _, exactOperator⟩ :=
    checkOriginalAverage_exact.mp accepted
  obtain ⟨_, _, _, sourceParsed⟩ := decodeBytes_sound sourceBytes
  obtain ⟨_, _, _, windowParsed⟩ := decodeBytes_sound windowBytes
  refine ⟨instant.instantaneous_realSupport (decodeTarget_valid sourceParsed) sourceKind, ?_, exactOperator,
    evidence.independent, uniformMean_bound instant average field loss (decodeTarget_valid windowParsed)
      averageKind evidence.integrable evidence.window_bound⟩
  intro same
  have kinds := congrArg TargetKey.kind same
  change instant.kind = average.kind at kinds
  rw [sourceKind, averageKind] at kinds
  contradiction

private theorem conversion_key {bytes limits packet}
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet) :
    packet.converted.key = packet.target.key := by
  have checked := decodeBytes_valid accepted
  unfold Packet.ValidConversion at checked
  split at checked
  · contradiction
  · obtain ⟨rfl, _, exactKey⟩ := checked
    exact exactKey

/-- Coordinate conversion preserves the selected physical-time field, averaging
map, and approved bound for the same point and window. -/
theorem convertedUniformMeanEvidence
    {instantBytes averageBytes instantLimits averageLimits instant average operator field loss approved}
    (convertedInstant : decodeBytes decodeValidPacket instantBytes instantLimits = some instant)
    (convertedWindow : decodeBytes decodeValidPacket averageBytes averageLimits = some average)
    (evidence : UniformMeanEvidence instant.target average.target operator field loss approved) :
    UniformMeanEvidence instant.converted average.converted operator field loss approved ∧
      average.converted.uniformCanonicalMean field - instant.converted.pointValue field =
        average.target.uniformCanonicalMean field - instant.target.pointValue field := by
  have instantKey := conversion_key convertedInstant
  have windowKey := conversion_key convertedWindow
  have windowSupport := (decodeBytes_realSupport_exact convertedWindow).1.symm
  have pointExact : instant.converted.pointValue field = instant.target.pointValue field := by
    unfold Target.pointValue
    rw [show instant.converted.canonicalSupport = instant.target.canonicalSupport from
      congrArg TargetKey.canonicalSupport instantKey]
  have mapExact : average.converted.uniformCanonicalMean = average.target.uniformCanonicalMean := by
    funext values
    simp only [Target.uniformCanonicalMean, windowSupport]
  refine ⟨⟨?_, ?_, evidence.loss_nonnegative, ?_⟩, by rw [mapExact, pointExact]⟩
  · simpa only [instantKey, windowKey, mapExact] using evidence.independent
  · simpa only [windowSupport] using evidence.integrable
  · simpa only [pointExact, windowSupport] using evidence.window_bound

#print axioms checkOriginalAverage_exact
#print axioms Target.instantaneous_realSupport
#print axioms checkOriginalAverage_uniformMean
#print axioms convertedUniformMeanEvidence

end GeoLean.General.TemporalTargetSource
