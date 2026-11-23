import GeoLean.Validation.AssemblageCalibratedLikelihood

/-! Locate the positive-conditioning part of the exact shared fraction
band. Endpoint zeros remain distinguishable from uniform positivity. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource

theorem fraction_as_blend {left right fraction : ℚ} (within : left ≤ fraction ∧ fraction ≤ right) :
    ∃ weight : ℚ, 0 ≤ weight ∧ weight ≤ 1 ∧ fraction = blend left right weight := by
  by_cases point : left = right
  · have same : fraction = left := le_antisymm (point ▸ within.2) within.1
    exact ⟨0, le_rfl, zero_le_one, by simp [blend, same]⟩
  · have width : 0 < right - left := sub_pos.mpr (lt_of_le_of_ne (within.1.trans within.2) point)
    let weight := (fraction - left) / (right - left)
    refine ⟨weight, div_nonneg (sub_nonneg.mpr within.1) width.le, ?_, ?_⟩
    · exact (div_le_one width).mpr (sub_le_sub_right within.2 left)
    · unfold blend weight
      field_simp [ne_of_gt width]
      ring

theorem likelihoodAt_masses_nonnegative {packet : Packet} (admitted : AdmittedPacket packet)
    {fraction : ℚ} (unit : 0 ≤ fraction ∧ fraction ≤ 1) :
    0 ≤ (likelihoodAt packet fraction).targetMass ∧ 0 ≤ (likelihoodAt packet fraction).alternativeMass :=
  ⟨mul_nonneg admitted.target.prior.1
      (admitted.target.likelihood_bounds admitted.response packet.observation.calls unit).1,
    mul_nonneg admitted.alternative.prior.1
      (admitted.alternative.likelihood_bounds admitted.response packet.observation.calls unit).1⟩

theorem blend_positive_iff {left right weight : ℚ} (leftNonnegative : 0 ≤ left)
    (rightNonnegative : 0 ≤ right) (unit : 0 ≤ weight ∧ weight ≤ 1) :
    0 < blend left right weight ↔ (weight < 1 ∧ 0 < left) ∨ (0 < weight ∧ 0 < right) := by
  have leftProduct := mul_nonneg (sub_nonneg.mpr unit.2) leftNonnegative
  have rightProduct := mul_nonneg unit.1 rightNonnegative
  constructor
  · intro positive
    have either : 0 < (1 - weight) * left ∨ 0 < weight * right := by
      by_contra! both
      unfold blend at positive
      linarith [both.1, both.2]
    simpa only [mul_pos_iff, sub_pos, not_lt_of_ge leftNonnegative, not_lt_of_ge rightNonnegative,
      and_false, or_false] using either
  · rintro (⟨below, positive⟩ | ⟨above, positive⟩)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr below) positive) rightProduct
    · exact add_pos_of_nonneg_of_pos leftProduct (mul_pos above positive)

inductive ConditioningScope
  | throughout
  | zeroLower
  | zeroUpper
  | absent
  deriving DecidableEq

def conditioningScope (left right : LikelihoodPoint) : ConditioningScope :=
  match left.positiveConditioning, right.positiveConditioning with
  | true, true => .throughout
  | false, true => .zeroLower
  | true, false => .zeroUpper
  | false, false => .absent

def ConditioningScope.AdmittedWeight (scope : ConditioningScope) (weight : ℚ) : Prop :=
  match scope with
  | .throughout => True
  | .zeroLower => 0 < weight
  | .zeroUpper => weight < 1
  | .absent => False

theorem conditioningScope_exact (left right : LikelihoodPoint) {weight : ℚ}
    (leftNonnegative : 0 ≤ left.conditioning) (rightNonnegative : 0 ≤ right.conditioning)
    (unit : 0 ≤ weight ∧ weight ≤ 1) :
    0 < blend left.conditioning right.conditioning weight ↔
      (conditioningScope left right).AdmittedWeight weight := by
  rw [blend_positive_iff leftNonnegative rightNonnegative unit]
  by_cases first : 0 < left.conditioning <;> by_cases second : 0 < right.conditioning
  · simp only [conditioningScope, LikelihoodPoint.positiveConditioning, first, second, decide_true,
      ConditioningScope.AdmittedWeight, and_true, iff_true]
    rcases eq_or_lt_of_le unit.2 with boundary | interior
    · exact Or.inr (boundary ▸ zero_lt_one)
    · exact Or.inl interior
  · simp [conditioningScope, LikelihoodPoint.positiveConditioning, ConditioningScope.AdmittedWeight, first, second]
  · simp [conditioningScope, LikelihoodPoint.positiveConditioning, ConditioningScope.AdmittedWeight, first, second]
  · simp [conditioningScope, LikelihoodPoint.positiveConditioning, ConditioningScope.AdmittedWeight, first, second]

theorem CheckedCalibratedOriginal.endpoint_mass_nonnegative {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    {closure : CheckedReferenceOriginals registration sources} (checked : CheckedCalibratedOriginal closure) :
    (0 ≤ checked.likelihoodEndpoints.1.targetMass ∧ 0 ≤ checked.likelihoodEndpoints.1.alternativeMass) ∧
      (0 ≤ checked.likelihoodEndpoints.2.targetMass ∧ 0 ≤ checked.likelihoodEndpoints.2.alternativeMass) := by
  obtain ⟨_, _, _, decoded⟩ := decodeBytes_sound replay.decoded.property
  have admitted := decodeValidPacket_admitted decoded
  have ordered := ((checked.batch.assess.band_exact _).mp checked.exact_support).2.1
  let support := checked.batch.mixtureSupport
  have orderedReal : (support.1 : ℝ) ≤ (support.2 : ℝ) := by exact_mod_cast ordered
  have low := (checked.batch.mixtureSupport_exact (support.1 : ℝ)).mp ⟨le_rfl, orderedReal⟩
  have high := (checked.batch.mixtureSupport_exact (support.2 : ℝ)).mp ⟨orderedReal, le_rfl⟩
  have unitLow : 0 ≤ support.1 ∧ support.1 ≤ 1 :=
    ⟨by exact_mod_cast low.1.1, by exact_mod_cast low.1.2⟩
  have unitHigh : 0 ≤ support.2 ∧ support.2 ≤ 1 :=
    ⟨by exact_mod_cast high.1.1, by exact_mod_cast high.1.2⟩
  exact ⟨likelihoodAt_masses_nonnegative admitted unitLow, likelihoodAt_masses_nonnegative admitted unitHigh⟩

theorem CheckedCalibratedOriginal.conditioning_scope_nonempty {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    {closure : CheckedReferenceOriginals registration sources} (checked : CheckedCalibratedOriginal closure) :
    conditioningScope checked.likelihoodEndpoints.1 checked.likelihoodEndpoints.2 ≠ .absent := by
  let support := checked.batch.mixtureSupport
  let fraction := replay.decoded.val.sharedFraction
  have within := checked.normalized_at_registered_fraction.2
  have withinRational : support.1 ≤ fraction ∧ fraction ≤ support.2 :=
    ⟨by exact_mod_cast within.1, by exact_mod_cast within.2⟩
  obtain ⟨weight, nonnegative, atMostOne, fractionExact⟩ := fraction_as_blend withinRational
  have positive : 0 < (likelihoodAt replay.decoded.val fraction).conditioning := by
    rw [likelihoodAt_registered]
    exact (decodeBytes_valid replay.decoded.property).2.2.2.2.2.2
  rw [fractionExact, conditioningAt_affine] at positive
  have masses := checked.endpoint_mass_nonnegative
  have admits := (conditioningScope_exact checked.likelihoodEndpoints.1 checked.likelihoodEndpoints.2
    (add_nonneg masses.1.1 masses.1.2) (add_nonneg masses.2.1 masses.2.2) ⟨nonnegative, atMostOne⟩).mp positive
  intro absent
  rw [absent] at admits
  exact admits

#print axioms fraction_as_blend
#print axioms likelihoodAt_masses_nonnegative
#print axioms conditioningScope_exact
#print axioms CheckedCalibratedOriginal.endpoint_mass_nonnegative
#print axioms CheckedCalibratedOriginal.conditioning_scope_nonempty

end GeoLean.Validation.AssemblageObservation
