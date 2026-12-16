import GeoLean.Numerics.BoundedIncrementProjection

/-!
# Exact joint signed differences of three nested observable enclosures

With independent admissible intervals for the coarse, middle and fine
observable values, the adjacent signed differences share the same middle
value. Their feasible set is the intersection of the two adjacent marginal
bands and one band on the sum of the differences. This characterizes the
image of the supplied interval box without assuming stochastic independence
or assigning a continuum limit to the finite refinement sequence.
-/

namespace GeoLean.Numerics.JointRefinementDifferences

open GeoLean.Numerics.BoundedIncrementProjection

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- There is a single admissible coarse, middle and fine triple realizing
    both differences exactly when all six displayed inequalities hold.
    Specializing to rational inputs also gives rational witnesses. -/
theorem adjacent_signed_image
    {coarseLo coarseHi middleLo middleHi fineLo fineHi first second : K}
    (coarseOrdered : coarseLo ≤ coarseHi) (middleOrdered : middleLo ≤ middleHi)
    (fineOrdered : fineLo ≤ fineHi) :
    (∃ coarse middle fine : K,
      (coarseLo ≤ coarse ∧ coarse ≤ coarseHi) ∧
      (middleLo ≤ middle ∧ middle ≤ middleHi) ∧
      (fineLo ≤ fine ∧ fine ≤ fineHi) ∧
      middle - coarse = first ∧ fine - middle = second) ↔
      (middleLo - coarseHi ≤ first ∧ first ≤ middleHi - coarseLo) ∧
      (fineLo - middleHi ≤ second ∧ second ≤ fineHi - middleLo) ∧
      (fineLo - coarseHi ≤ first + second ∧ first + second ≤ fineHi - coarseLo) := by
  constructor
  · rintro ⟨coarse, middle, fine, ⟨cLo, cHi⟩, ⟨mLo, mHi⟩, ⟨fLo, fHi⟩, one, two⟩
    exact ⟨⟨by linarith only [mLo, cHi, one], by linarith only [mHi, cLo, one]⟩,
      ⟨by linarith only [fLo, mHi, two], by linarith only [fHi, mLo, two]⟩,
      ⟨by linarith only [fLo, cHi, one, two], by linarith only [fHi, cLo, one, two]⟩⟩
  · rintro ⟨⟨firstLo, firstHi⟩, ⟨secondLo, secondHi⟩, ⟨sumLo, sumHi⟩⟩
    have witness :=
      (interior_elimination (x := first) (z := -second)
        (a := coarseLo) (b := coarseHi) (c := -fineHi) (d := -fineLo)
        coarseOrdered (neg_le_neg fineOrdered) middleOrdered).mpr
        ⟨⟨firstLo, firstHi⟩,
          ⟨by linarith only [secondHi], by linarith only [secondLo]⟩,
          ⟨by linarith only [sumHi], by linarith only [sumLo]⟩⟩
    obtain ⟨middle, mLo, mHi, cLo, cHi, fLo, fHi⟩ := witness
    exact ⟨middle - first, middle, middle + second, ⟨cLo, cHi⟩, ⟨mLo, mHi⟩,
      ⟨by linarith only [fHi], by linarith only [fLo]⟩, by ring, by ring⟩

end GeoLean.Numerics.JointRefinementDifferences
