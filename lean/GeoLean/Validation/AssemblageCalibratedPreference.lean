import GeoLean.Validation.AssemblageOriginalPosteriorBand

/-! Compare the target to the alternative across positive conditioning
on the exact calibrated band. A boundary tie remains explicit. -/
namespace GeoLean.Validation.AssemblageObservation

open SharedSystematicConsistency (Band)

inductive PreferenceStatus
  | targetAbove
  | targetBelow
  | equal
  | opposite
  | boundaryTie
  deriving DecidableEq

def targetPreference (band : Band) : PreferenceStatus :=
  if (1 / 2 : ℚ) < band.1 then .targetAbove
  else if band.2 < 1 / 2 then .targetBelow
  else if band.1 = 1 / 2 ∧ band.2 = 1 / 2 then .equal
  else if band.1 < 1 / 2 ∧ (1 / 2 : ℚ) < band.2 then .opposite
  else .boundaryTie

def PreferenceStatus.MatchesBand (status : PreferenceStatus) (band : Band) : Prop :=
  match status with
  | .targetAbove => (1 / 2 : ℚ) < band.1
  | .targetBelow => band.2 < 1 / 2
  | .equal => band.1 = 1 / 2 ∧ band.2 = 1 / 2
  | .opposite => band.1 < 1 / 2 ∧ (1 / 2 : ℚ) < band.2
  | .boundaryTie => (band.1 = 1 / 2 ∧ (1 / 2 : ℚ) < band.2) ∨
      (band.1 < 1 / 2 ∧ band.2 = 1 / 2)

theorem targetPreference_matches (band : Band) : (targetPreference band).MatchesBand band := by
  unfold targetPreference
  split
  · assumption
  · rename_i notAbove
    split
    · assumption
    · rename_i notBelow
      split
      · assumption
      · rename_i notEqual
        split
        · assumption
        · rename_i notOpposite
          change (band.1 = 1 / 2 ∧ (1 / 2 : ℚ) < band.2) ∨
            (band.1 < 1 / 2 ∧ band.2 = 1 / 2)
          by_cases lower : band.1 < 1 / 2
          · have upperAtMost : band.2 ≤ 1 / 2 := le_of_not_gt (fun upper => notOpposite ⟨lower, upper⟩)
            exact Or.inr ⟨lower, le_antisymm upperAtMost (le_of_not_gt notBelow)⟩
          · have lowerEqual : band.1 = 1 / 2 := le_antisymm (le_of_not_gt notAbove) (le_of_not_gt lower)
            exact Or.inl ⟨lowerEqual, lt_of_le_of_ne (le_of_not_gt notBelow) (fun same =>
              notEqual ⟨lowerEqual, same.symm⟩)⟩

def PreferenceStatus.uniformOrdering : PreferenceStatus → Option Ordering
  | .targetAbove => some .gt
  | .targetBelow => some .lt
  | .equal => some .eq
  | .opposite | .boundaryTie => none

def comparesToHalf (direction : Ordering) (posterior : ℚ) : Prop :=
  match direction with
  | .gt => (1 / 2 : ℚ) < posterior
  | .lt => posterior < 1 / 2
  | .eq => posterior = 1 / 2

theorem PreferenceStatus.uniform_sound {status : PreferenceStatus} {band : Band} {direction : Ordering}
    (valid : status.MatchesBand band) {value : ℚ} (inside : band.1 ≤ value ∧ value ≤ band.2)
    (reported : status.uniformOrdering = some direction) :
    comparesToHalf direction value := by
  cases status <;> simp only [uniformOrdering, Option.some.injEq] at reported
  · subst direction
    exact lt_of_lt_of_le valid inside.1
  · subst direction
    exact lt_of_le_of_lt inside.2 valid
  · subst direction
    exact le_antisymm (inside.2.trans_eq valid.2) (valid.1.symm.trans_le inside.1)
  · contradiction
  · contradiction

theorem OriginalPosteriorBand.uniform_preference {left right : LikelihoodPoint}
    (posterior : OriginalPosteriorBand left right)
    (leftMasses : 0 ≤ left.targetMass ∧ 0 ≤ left.alternativeMass)
    (rightMasses : 0 ≤ right.targetMass ∧ 0 ≤ right.alternativeMass)
    {weight : ℚ} (unit : 0 ≤ weight ∧ weight ≤ 1)
    (positive : 0 < (left.interpolate right weight).conditioning) {direction : Ordering}
    (reported : (targetPreference posterior.target).uniformOrdering = some direction) :
    comparesToHalf direction ((left.interpolate right weight).targetMass /
      (left.interpolate right weight).conditioning) :=
  PreferenceStatus.uniform_sound (targetPreference_matches posterior.target)
    (posterior.encloses leftMasses rightMasses unit positive).1 reported

theorem OriginalPosteriorBand.opposite_witnesses {left right : LikelihoodPoint}
    (posterior : OriginalPosteriorBand left right) (opposite : targetPreference posterior.target = .opposite) :
    (left.targetPosterior? = some posterior.target.1 ∨ right.targetPosterior? = some posterior.target.1) ∧
    posterior.target.1 < 1 / 2 ∧
    (left.targetPosterior? = some posterior.target.2 ∨ right.targetPosterior? = some posterior.target.2) ∧
    (1 / 2 : ℚ) < posterior.target.2 := by
  have signs := targetPreference_matches posterior.target
  rw [opposite] at signs
  have witnesses := targetPosteriorBounds_attained posterior.exact_target
  exact ⟨witnesses.1, signs.1, witnesses.2, signs.2⟩

#print axioms targetPreference_matches
#print axioms PreferenceStatus.uniform_sound
#print axioms OriginalPosteriorBand.uniform_preference
#print axioms OriginalPosteriorBand.opposite_witnesses

end GeoLean.Validation.AssemblageObservation
