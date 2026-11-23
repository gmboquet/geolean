import GeoLean.Validation.AssemblageCalibratedPosterior

/-! Project both sharp posterior bands from the exact calibrated original
and enclose the posterior at its registered observation fraction. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource
open SharedSystematicConsistency (Band)

private theorem posterior_absent_scope (left right : LikelihoodPoint)
    (missing : targetPosteriorBounds left right = none) : conditioningScope left right = .absent := by
  by_cases first : 0 < left.conditioning <;> by_cases last : 0 < right.conditioning <;>
    simp! [targetPosteriorBounds, LikelihoodPoint.targetPosterior?, LikelihoodPoint.positiveConditioning,
      conditioningScope, first, last] at missing ⊢

structure OriginalPosteriorBand (left right : LikelihoodPoint) where
  target : Band
  exact_target : targetPosteriorBounds left right = some target

def OriginalPosteriorBand.alternative {left right : LikelihoodPoint}
    (posterior : OriginalPosteriorBand left right) : Band :=
  (1 - posterior.target.2, 1 - posterior.target.1)

theorem OriginalPosteriorBand.encloses {left right : LikelihoodPoint}
    (posterior : OriginalPosteriorBand left right)
    (leftMasses : 0 ≤ left.targetMass ∧ 0 ≤ left.alternativeMass)
    (rightMasses : 0 ≤ right.targetMass ∧ 0 ≤ right.alternativeMass)
    {weight : ℚ} (unit : 0 ≤ weight ∧ weight ≤ 1)
    (positive : 0 < (left.interpolate right weight).conditioning) :
    let point := left.interpolate right weight
    (posterior.target.1 ≤ point.targetMass / point.conditioning ∧
      point.targetMass / point.conditioning ≤ posterior.target.2) ∧
    (posterior.alternative.1 ≤ point.alternativeMass / point.conditioning ∧
      point.alternativeMass / point.conditioning ≤ posterior.alternative.2) := by
  let point := left.interpolate right weight
  have target := targetPosteriorBounds_sound leftMasses rightMasses posterior.exact_target unit positive
  have normalized : point.targetMass / point.conditioning + point.alternativeMass / point.conditioning = 1 := by
    rw [← add_div]
    exact div_self (ne_of_gt positive)
  refine ⟨target, ?_, ?_⟩
  · change 1 - posterior.target.2 ≤ point.alternativeMass / point.conditioning
    linarith [target.2]
  · change point.alternativeMass / point.conditioning ≤ 1 - posterior.target.1
    linarith [target.1]

def CheckedCalibratedOriginal.posteriorBand {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    {closure : CheckedReferenceOriginals registration sources} (checked : CheckedCalibratedOriginal closure) :
    OriginalPosteriorBand checked.likelihoodEndpoints.1 checked.likelihoodEndpoints.2 :=
  match computed : targetPosteriorBounds checked.likelihoodEndpoints.1 checked.likelihoodEndpoints.2 with
  | some target => ⟨target, computed⟩
  | none => False.elim (checked.conditioning_scope_nonempty (posterior_absent_scope _ _ computed))

theorem CheckedCalibratedOriginal.posterior_enclosed {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    {closure : CheckedReferenceOriginals registration sources} (checked : CheckedCalibratedOriginal closure)
    {fraction : ℚ} (within : checked.batch.mixtureSupport.1 ≤ fraction ∧ fraction ≤ checked.batch.mixtureSupport.2)
    (positive : 0 < (likelihoodAt replay.decoded.val fraction).conditioning) :
    let point := likelihoodAt replay.decoded.val fraction
    let band := checked.posteriorBand
    (band.target.1 ≤ point.targetMass / point.conditioning ∧ point.targetMass / point.conditioning ≤ band.target.2) ∧
    (band.alternative.1 ≤ point.alternativeMass / point.conditioning ∧
      point.alternativeMass / point.conditioning ≤ band.alternative.2) := by
  obtain ⟨weight, nonnegative, atMostOne, exactFraction⟩ := fraction_as_blend within
  have interpolated : likelihoodAt replay.decoded.val fraction =
      checked.likelihoodEndpoints.1.interpolate checked.likelihoodEndpoints.2 weight := by
    rw [exactFraction, likelihoodAt_affine]
    rfl
  rw [interpolated] at positive ⊢
  have masses := checked.endpoint_mass_nonnegative
  exact checked.posteriorBand.encloses masses.1 masses.2 ⟨nonnegative, atMostOne⟩ positive

theorem CheckedCalibratedOriginal.registered_posterior_enclosed {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    {closure : CheckedReferenceOriginals registration sources} (checked : CheckedCalibratedOriginal closure) :
    let point := likelihoodAt replay.decoded.val replay.decoded.val.sharedFraction
    let band := checked.posteriorBand
    (band.target.1 ≤ point.targetMass / point.conditioning ∧ point.targetMass / point.conditioning ≤ band.target.2) ∧
    (band.alternative.1 ≤ point.alternativeMass / point.conditioning ∧
      point.alternativeMass / point.conditioning ≤ band.alternative.2) := by
  have within := checked.normalized_at_registered_fraction.2
  exact checked.posterior_enclosed ⟨by exact_mod_cast within.1, by exact_mod_cast within.2⟩
    checked.normalized_at_registered_fraction.1.1

#print axioms OriginalPosteriorBand.encloses
#print axioms CheckedCalibratedOriginal.posteriorBand
#print axioms CheckedCalibratedOriginal.posterior_enclosed
#print axioms CheckedCalibratedOriginal.registered_posterior_enclosed

end GeoLean.Validation.AssemblageObservation
