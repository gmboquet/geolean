import GeoLean.Numerics.ClippedIntegralBudget
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Paired absolute-loss differences under a shared reading

All predictions in a sum use the same uncertain scalar reading. The
absolute-loss differences are affine wherever no prediction lies in the
open interval. A finite set containing the observation endpoints and all
in-range predictions therefore contains the exact extrema.
-/

namespace GeoLean.Statistics.SharedReadingAbsoluteLoss

open Set
open scoped BigOperators

def interpolate (left right fraction : ℝ) : ℝ :=
  (1 - fraction) * left + fraction * right

def pairedAbsoluteLossDifference {ι : Type*} (samples : Finset ι)
    (old new weight : ι → ℝ) (reading : ℝ) : ℝ :=
  ∑ i ∈ samples, weight i * (|old i - reading| - |new i - reading|)

/-- A prediction at either endpoint also gives an affine branch over the
closed interval. The reading remains common to both losses. -/
theorem absolute_loss_affine {prediction left right fraction : ℝ}
    (ordered : left ≤ right) (fractionLow : 0 ≤ fraction) (fractionHigh : fraction ≤ 1)
    (noInteriorPrediction : prediction ≤ left ∨ right ≤ prediction) :
    |prediction - interpolate left right fraction| =
      interpolate |prediction - left| |prediction - right| fraction := by
  have readingBounds :=
    GeoLean.Numerics.ClippedIntegralBudget.affine_interpolant_bounds
      (x := left) (y := right) fractionLow fractionHigh
  rw [min_eq_left ordered, max_eq_right ordered] at readingBounds
  change left ≤ interpolate left right fraction ∧
    interpolate left right fraction ≤ right at readingBounds
  rcases noInteriorPrediction with below | above
  · rw [abs_of_nonpos (sub_nonpos.mpr (below.trans readingBounds.1)),
        abs_of_nonpos (sub_nonpos.mpr below), abs_of_nonpos (sub_nonpos.mpr (below.trans ordered))]
    unfold interpolate
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (readingBounds.2.trans above)),
        abs_of_nonneg (sub_nonneg.mpr (ordered.trans above)), abs_of_nonneg (sub_nonneg.mpr above)]
    unfold interpolate
    ring

/-- The same affine coordinate applies to every error and both arms.
Repeated prediction values and signed fixed weights are admitted. -/
theorem paired_loss_affine {ι : Type*} (samples : Finset ι) (old new weight : ι → ℝ)
    {left right fraction : ℝ} (ordered : left ≤ right) (fractionLow : 0 ≤ fraction)
    (fractionHigh : fraction ≤ 1)
    (oldSide : ∀ i ∈ samples, old i ≤ left ∨ right ≤ old i)
    (newSide : ∀ i ∈ samples, new i ≤ left ∨ right ≤ new i) :
    pairedAbsoluteLossDifference samples old new weight (interpolate left right fraction) =
      interpolate (pairedAbsoluteLossDifference samples old new weight left)
        (pairedAbsoluteLossDifference samples old new weight right) fraction := by
  unfold pairedAbsoluteLossDifference
  calc
    _ = ∑ i ∈ samples,
        ((1 - fraction) * (weight i * (|old i - left| - |new i - left|)) +
          fraction * (weight i * (|old i - right| - |new i - right|))) := by
      apply Finset.sum_congr rfl
      intro i member
      rw [absolute_loss_affine ordered fractionLow fractionHigh (oldSide i member),
          absolute_loss_affine ordered fractionLow fractionHigh (newSide i member)]
      unfold interpolate
      ring
    _ = _ := by simp only [interpolate, Finset.sum_add_distrib, Finset.mul_sum]

theorem paired_loss_between_endpoints {ι : Type*} (samples : Finset ι)
    (old new weight : ι → ℝ) {left right reading : ℝ}
    (readingLow : left ≤ reading) (readingHigh : reading ≤ right)
    (oldSide : ∀ i ∈ samples, old i ≤ left ∨ right ≤ old i)
    (newSide : ∀ i ∈ samples, new i ≤ left ∨ right ≤ new i) :
    let score := pairedAbsoluteLossDifference samples old new weight
    min (score left) (score right) ≤ score reading ∧
      score reading ≤ max (score left) (score right) := by
  let score := pairedAbsoluteLossDifference samples old new weight
  change min (score left) (score right) ≤ score reading ∧
    score reading ≤ max (score left) (score right)
  by_cases same : left = right
  · have sameReading : reading = left := le_antisymm (readingHigh.trans_eq same.symm) readingLow
    simp [← same, sameReading]
  have ordered : left ≤ right := readingLow.trans readingHigh
  have positive : 0 < right - left := sub_pos.mpr (lt_of_le_of_ne ordered same)
  let fraction := (reading - left) / (right - left)
  have low : 0 ≤ fraction := div_nonneg (sub_nonneg.mpr readingLow) positive.le
  have high : fraction ≤ 1 := by
    apply (div_le_iff₀ positive).2
    linarith only [readingHigh]
  have reconstruction : interpolate left right fraction = reading := by
    dsimp [interpolate, fraction]
    field_simp [positive.ne'] <;> ring
  have affine := paired_loss_affine samples old new weight ordered low high oldSide newSide
  change score (interpolate left right fraction) =
    interpolate (score left) (score right) fraction at affine
  rw [reconstruction] at affine
  rw [affine]
  exact GeoLean.Numerics.ClippedIntegralBudget.affine_interpolant_bounds low high

/-- A finite candidate roster lets us use the immediately surrounding
members of the roster, without assuming the actual reading is a member. -/
theorem breakpoint_neighbours (candidates : Finset ℝ) {lower upper reading : ℝ}
    (lowerMember : lower ∈ candidates) (upperMember : upper ∈ candidates)
    (readingLow : lower ≤ reading) (readingHigh : reading ≤ upper) :
    ∃ left ∈ candidates, ∃ right ∈ candidates,
      lower ≤ left ∧ left ≤ reading ∧ reading ≤ right ∧ right ≤ upper ∧
      ∀ point ∈ candidates, point ≤ left ∨ right ≤ point := by
  classical
  let below := candidates.filter (fun point => point ≤ reading)
  let above := candidates.filter (fun point => reading ≤ point)
  have lowerBelow : lower ∈ below := Finset.mem_filter.mpr ⟨lowerMember, readingLow⟩
  have upperAbove : upper ∈ above := Finset.mem_filter.mpr ⟨upperMember, readingHigh⟩
  let left := below.max' ⟨lower, lowerBelow⟩
  let right := above.min' ⟨upper, upperAbove⟩
  have leftIn : left ∈ below := Finset.max'_mem _ _
  have rightIn : right ∈ above := Finset.min'_mem _ _
  have l := Finset.mem_filter.mp leftIn
  have r := Finset.mem_filter.mp rightIn
  refine ⟨left, l.1, right, r.1, Finset.le_max' below lower lowerBelow, l.2, r.2,
    Finset.min'_le above upper upperAbove, ?_⟩
  intro point member
  rcases le_total point reading with before | after
  · exact Or.inl (Finset.le_max' below point (Finset.mem_filter.mpr ⟨member, before⟩))
  · exact Or.inr (Finset.min'_le above point (Finset.mem_filter.mpr ⟨member, after⟩))

/-- The finite candidate roster contains readings attaining both global
extrema on the closed admissible range. No trend or distinctness
condition is imposed on the pairs. -/
theorem finite_candidates_attain_extrema {ι : Type*} (samples : Finset ι)
    (old new weight : ι → ℝ) (candidates : Finset ℝ) {lower upper : ℝ}
    (lowerMember : lower ∈ candidates) (upperMember : upper ∈ candidates)
    (allInside : ∀ point ∈ candidates, point ∈ Icc lower upper)
    (oldIncluded : ∀ i ∈ samples, old i ∈ Icc lower upper → old i ∈ candidates)
    (newIncluded : ∀ i ∈ samples, new i ∈ Icc lower upper → new i ∈ candidates) :
    let score := pairedAbsoluteLossDifference samples old new weight
    ∃ bestLow ∈ candidates, ∃ bestHigh ∈ candidates,
      bestLow ∈ Icc lower upper ∧ bestHigh ∈ Icc lower upper ∧
        ∀ reading ∈ Icc lower upper, score bestLow ≤ score reading ∧ score reading ≤ score bestHigh := by
  let score := pairedAbsoluteLossDifference samples old new weight
  change ∃ bestLow ∈ candidates, ∃ bestHigh ∈ candidates,
    bestLow ∈ Icc lower upper ∧ bestHigh ∈ Icc lower upper ∧
      ∀ reading ∈ Icc lower upper, score bestLow ≤ score reading ∧ score reading ≤ score bestHigh
  classical
  let values := candidates.image score
  have nonempty : values.Nonempty := ⟨score lower, Finset.mem_image.mpr ⟨lower, lowerMember, rfl⟩⟩
  obtain ⟨bestLow, lowMember, lowScore⟩ := Finset.mem_image.mp (Finset.min'_mem values nonempty)
  obtain ⟨bestHigh, highMember, highScore⟩ := Finset.mem_image.mp (Finset.max'_mem values nonempty)
  have lowerThan (point : ℝ) (member : point ∈ candidates) : score bestLow ≤ score point := by
    rw [lowScore]
    exact Finset.min'_le values _ (Finset.mem_image.mpr ⟨point, member, rfl⟩)
  have higherThan (point : ℝ) (member : point ∈ candidates) : score point ≤ score bestHigh := by
    rw [highScore]
    exact Finset.le_max' values _ (Finset.mem_image.mpr ⟨point, member, rfl⟩)
  refine ⟨bestLow, lowMember, bestHigh, highMember, allInside bestLow lowMember, allInside bestHigh highMember, ?_⟩
  intro reading readingIn
  obtain ⟨left, leftIn, right, rightIn, lowerLeft, leftReading, readingRight, rightUpper, noInterior⟩ :=
    breakpoint_neighbours candidates lowerMember upperMember readingIn.1 readingIn.2
  have sides (prediction : ℝ) (includePrediction : prediction ∈ Icc lower upper → prediction ∈ candidates) :
      prediction ≤ left ∨ right ≤ prediction := by
    by_cases included : prediction ∈ Icc lower upper
    · exact noInterior prediction (includePrediction included)
    · by_cases small : prediction ≤ left
      · exact Or.inl small
      · have beyond : upper < prediction := by
          by_contra! within
          exact included ⟨lowerLeft.trans (le_of_lt (lt_of_not_ge small)), within⟩
        exact Or.inr (rightUpper.trans beyond.le)
  have localBounds := paired_loss_between_endpoints samples old new weight leftReading readingRight
    (fun i member => sides (old i) (oldIncluded i member))
    (fun i member => sides (new i) (newIncluded i member))
  exact ⟨(le_min (lowerThan left leftIn) (lowerThan right rightIn)).trans localBounds.1,
    localBounds.2.trans (max_le (higherThan left leftIn) (higherThan right rightIn))⟩

section IntervalForecasts

noncomputable section

/-- An admissible forecast interval on the same real scale as the reading. -/
structure ForecastInterval where
  lower : ℝ
  upper : ℝ
  ordered : lower ≤ upper

abbrev ForecastInterval.Contains (band : ForecastInterval) (prediction : ℝ) : Prop :=
  prediction ∈ Icc band.lower band.upper

def ForecastInterval.width (band : ForecastInterval) : ℝ :=
  band.upper - band.lower

def ForecastInterval.midpoint (band : ForecastInterval) : ℝ :=
  (band.lower + band.upper) / 2

def ForecastInterval.endpoint (band : ForecastInterval) : Bool → ℝ
  | true => band.lower
  | false => band.upper

def ForecastInterval.nearestLoss (band : ForecastInterval) (reading : ℝ) : ℝ :=
  (|band.lower - reading| + |band.upper - reading|) / 2 - band.width / 2

def ForecastInterval.furthestLoss (band : ForecastInterval) (reading : ℝ) : ℝ :=
  |band.midpoint - reading| + band.width / 2

/-- The endpoint-loss decomposition gives an attained nearest error. -/
theorem ForecastInterval.nearestLoss_attained (band : ForecastInterval) (reading : ℝ) :
    ∃ prediction, band.Contains prediction ∧ |prediction - reading| = band.nearestLoss reading ∧
      ∀ x, band.Contains x → band.nearestLoss reading ≤ |x - reading| := by
  by_cases below : reading ≤ band.lower
  · have form : band.nearestLoss reading = band.lower - reading := by
      unfold nearestLoss width
      rw [abs_of_nonneg (sub_nonneg.mpr below),
        abs_of_nonneg (sub_nonneg.mpr (below.trans band.ordered))]
      ring
    refine ⟨band.lower, ⟨le_rfl, band.ordered⟩, ?_, ?_⟩
    · rw [form, abs_of_nonneg (sub_nonneg.mpr below)]
    · intro x inside
      rw [form, abs_of_nonneg (sub_nonneg.mpr (below.trans inside.1))]
      exact sub_le_sub_right inside.1 reading
  by_cases above : band.upper ≤ reading
  · have form : band.nearestLoss reading = reading - band.upper := by
      unfold nearestLoss width
      rw [abs_of_nonpos (sub_nonpos.mpr (band.ordered.trans above)),
        abs_of_nonpos (sub_nonpos.mpr above)]
      ring
    refine ⟨band.upper, ⟨band.ordered, le_rfl⟩, ?_, ?_⟩
    · rw [form, abs_of_nonpos (sub_nonpos.mpr above)]
      ring
    · intro x inside
      rw [form, abs_of_nonpos (sub_nonpos.mpr (inside.2.trans above))]
      linarith only [inside.2]
  have inside : band.Contains reading := ⟨(lt_of_not_ge below).le, (lt_of_not_ge above).le⟩
  have form : band.nearestLoss reading = 0 := by
    unfold nearestLoss width
    rw [abs_of_nonpos (sub_nonpos.mpr inside.1), abs_of_nonneg (sub_nonneg.mpr inside.2)]
    ring
  refine ⟨reading, inside, by simp [form], ?_⟩
  intro x _
  rw [form]
  exact abs_nonneg (x - reading)

/-- The midpoint loss plus half the width gives an attained furthest error. -/
theorem ForecastInterval.furthestLoss_attained (band : ForecastInterval) (reading : ℝ) :
    ∃ prediction, band.Contains prediction ∧ |prediction - reading| = band.furthestLoss reading ∧
      ∀ x, band.Contains x → |x - reading| ≤ band.furthestLoss reading := by
  by_cases below : reading ≤ band.midpoint
  · have center : reading ≤ (band.lower + band.upper) / 2 := below
    have underUpper : reading ≤ band.upper := by linarith only [center, band.ordered]
    have form : band.furthestLoss reading = band.upper - reading := by
      unfold furthestLoss
      rw [abs_of_nonneg (sub_nonneg.mpr below)]
      unfold midpoint width
      ring
    refine ⟨band.upper, ⟨band.ordered, le_rfl⟩, ?_, ?_⟩
    · rw [form, abs_of_nonneg (sub_nonneg.mpr underUpper)]
    · intro x inside
      rw [form, abs_le]
      exact ⟨by linarith only [center, inside.1], sub_le_sub_right inside.2 reading⟩
  have above : band.midpoint ≤ reading := (lt_of_not_ge below).le
  have center : (band.lower + band.upper) / 2 ≤ reading := above
  have overLower : band.lower ≤ reading := by linarith only [center, band.ordered]
  have form : band.furthestLoss reading = reading - band.lower := by
    unfold furthestLoss
    rw [abs_of_nonpos (sub_nonpos.mpr above)]
    unfold midpoint width
    ring
  refine ⟨band.lower, ⟨le_rfl, band.ordered⟩, ?_, ?_⟩
  · rw [form, abs_of_nonpos (sub_nonpos.mpr overLower)]
    ring
  · intro x inside
    rw [form, abs_le]
    exact ⟨by linarith only [inside.1], by linarith only [center, inside.2]⟩

structure IntervalLossPair where
  oldForecast : ForecastInterval
  newForecast : ForecastInterval
  weight : ℝ

/-- Negative weights exchange the forecast intervals before forming the two envelopes. -/
def IntervalLossPair.orientedOld (pair : IntervalLossPair) : ForecastInterval :=
  if pair.weight < 0 then pair.newForecast else pair.oldForecast

def IntervalLossPair.orientedNew (pair : IntervalLossPair) : ForecastInterval :=
  if pair.weight < 0 then pair.oldForecast else pair.newForecast

def IntervalLossPair.lowerEnvelope (pair : IntervalLossPair) (reading : ℝ) : ℝ :=
  |pair.weight| * (pair.orientedOld.nearestLoss reading - pair.orientedNew.furthestLoss reading)

def IntervalLossPair.upperEnvelope (pair : IntervalLossPair) (reading : ℝ) : ℝ :=
  |pair.weight| * (pair.orientedOld.furthestLoss reading - pair.orientedNew.nearestLoss reading)

def IntervalLossPair.offset (pair : IntervalLossPair) : ℝ :=
  (|pair.weight| / 2) * (pair.orientedOld.width + pair.orientedNew.width)

def IntervalLossPair.lowerPointPair (pair : IntervalLossPair) (side : Bool) : ℝ × ℝ :=
  (pair.orientedOld.endpoint side, pair.orientedNew.midpoint)

def IntervalLossPair.upperPointPair (pair : IntervalLossPair) (side : Bool) : ℝ × ℝ :=
  (pair.orientedOld.midpoint, pair.orientedNew.endpoint side)

private theorem ordered_interval_loss_bounds (oldBand newBand : ForecastInterval)
    {old new weight : ℝ} (reading : ℝ) (nonnegative : 0 ≤ weight)
    (oldInside : oldBand.Contains old) (newInside : newBand.Contains new) :
    weight * (oldBand.nearestLoss reading - newBand.furthestLoss reading) ≤
      weight * (|old - reading| - |new - reading|) ∧
    weight * (|old - reading| - |new - reading|) ≤
      weight * (oldBand.furthestLoss reading - newBand.nearestLoss reading) := by
  obtain ⟨_, _, _, oldNear⟩ := oldBand.nearestLoss_attained reading
  obtain ⟨_, _, _, oldFar⟩ := oldBand.furthestLoss_attained reading
  obtain ⟨_, _, _, newNear⟩ := newBand.nearestLoss_attained reading
  obtain ⟨_, _, _, newFar⟩ := newBand.furthestLoss_attained reading
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub (oldNear old oldInside) (newFar new newInside)) nonnegative,
    mul_le_mul_of_nonneg_left (sub_le_sub (oldFar old oldInside) (newNear new newInside)) nonnegative⟩

theorem IntervalLossPair.encloses (pair : IntervalLossPair) {old new : ℝ}
    (reading : ℝ) (oldInside : pair.oldForecast.Contains old) (newInside : pair.newForecast.Contains new) :
    pair.lowerEnvelope reading ≤ pair.weight * (|old - reading| - |new - reading|) ∧
      pair.weight * (|old - reading| - |new - reading|) ≤ pair.upperEnvelope reading := by
  by_cases negative : pair.weight < 0
  · have bounds := ordered_interval_loss_bounds pair.newForecast pair.oldForecast reading
      (neg_nonneg.mpr negative.le) newInside oldInside
    have same : -pair.weight * (|new - reading| - |old - reading|) =
        pair.weight * (|old - reading| - |new - reading|) := by ring
    rw [same] at bounds
    simpa only [lowerEnvelope, upperEnvelope, orientedOld, orientedNew, if_pos negative,
      abs_of_neg negative] using bounds
  · have nonnegative := le_of_not_gt negative
    simpa only [lowerEnvelope, upperEnvelope, orientedOld, orientedNew, if_neg negative,
      abs_of_nonneg nonnegative] using
      ordered_interval_loss_bounds pair.oldForecast pair.newForecast reading nonnegative oldInside newInside

/-- One shared reading is used by both bounds and every row of the realized loss. -/
theorem shared_interval_loss_enclosed {ι : Type*} (samples : Finset ι)
    (pairs : ι → IntervalLossPair) (old new : ι → ℝ) (reading : ℝ)
    (oldInside : ∀ i ∈ samples, (pairs i).oldForecast.Contains (old i))
    (newInside : ∀ i ∈ samples, (pairs i).newForecast.Contains (new i)) :
    (∑ i ∈ samples, (pairs i).lowerEnvelope reading) ≤
      pairedAbsoluteLossDifference samples old new (fun i => (pairs i).weight) reading ∧
    pairedAbsoluteLossDifference samples old new (fun i => (pairs i).weight) reading ≤
      ∑ i ∈ samples, (pairs i).upperEnvelope reading := by
  unfold pairedAbsoluteLossDifference
  exact ⟨Finset.sum_le_sum fun i hi => ((pairs i).encloses reading (oldInside i hi) (newInside i hi)).1,
    Finset.sum_le_sum fun i hi => ((pairs i).encloses reading (oldInside i hi) (newInside i hi)).2⟩

/-- Two fixed prediction pairs per row, together with a reading-independent
offset, give exactly the lower envelope supplied to the shared-reading scan. -/
theorem interval_lower_sum_as_paired {ι : Type*} (samples : Finset ι)
    (pairs : ι → IntervalLossPair) (reading : ℝ) :
    (∑ i ∈ samples, (pairs i).lowerEnvelope reading) =
      pairedAbsoluteLossDifference (samples ×ˢ (Finset.univ : Finset Bool))
        (fun p => ((pairs p.1).lowerPointPair p.2).1) (fun p => ((pairs p.1).lowerPointPair p.2).2)
        (fun p => |(pairs p.1).weight| / 2) reading - ∑ i ∈ samples, (pairs i).offset := by
  unfold pairedAbsoluteLossDifference
  rw [Finset.sum_product, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, IntervalLossPair.lowerEnvelope, IntervalLossPair.lowerPointPair,
    IntervalLossPair.offset, ForecastInterval.endpoint, ForecastInterval.nearestLoss,
    ForecastInterval.furthestLoss]
  ring

/-- The upper envelope uses the other two fixed pairs and the same offset. -/
theorem interval_upper_sum_as_paired {ι : Type*} (samples : Finset ι)
    (pairs : ι → IntervalLossPair) (reading : ℝ) :
    (∑ i ∈ samples, (pairs i).upperEnvelope reading) =
      pairedAbsoluteLossDifference (samples ×ˢ (Finset.univ : Finset Bool))
        (fun p => ((pairs p.1).upperPointPair p.2).1) (fun p => ((pairs p.1).upperPointPair p.2).2)
        (fun p => |(pairs p.1).weight| / 2) reading + ∑ i ∈ samples, (pairs i).offset := by
  unfold pairedAbsoluteLossDifference
  rw [Finset.sum_product, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, IntervalLossPair.upperEnvelope, IntervalLossPair.upperPointPair,
    IntervalLossPair.offset, ForecastInterval.endpoint, ForecastInterval.nearestLoss,
    ForecastInterval.furthestLoss]
  ring


/-- Any candidate roster containing the endpoints and all in-range point atoms
contains a minimizer of the lower envelope and a maximizer of the upper one. -/
theorem finite_interval_candidates_enclose {ι : Type*} (samples : Finset ι)
    (pairs : ι → IntervalLossPair) (candidates : Finset ℝ) {lower upper : ℝ}
    (lowerMember : lower ∈ candidates) (upperMember : upper ∈ candidates)
    (allInside : ∀ point ∈ candidates, point ∈ Icc lower upper)
    (included : ∀ i ∈ samples, ∀ side : Bool, ∀ point : ℝ,
      (point = ((pairs i).lowerPointPair side).1 ∨
        point = ((pairs i).lowerPointPair side).2 ∨
        point = ((pairs i).upperPointPair side).1 ∨
        point = ((pairs i).upperPointPair side).2) →
      point ∈ Icc lower upper → point ∈ candidates) :
    ∃ bestLow ∈ candidates, ∃ bestHigh ∈ candidates, ∀ reading ∈ Icc lower upper,
      (∑ i ∈ samples, (pairs i).lowerEnvelope bestLow) ≤ (∑ i ∈ samples, (pairs i).lowerEnvelope reading) ∧
      (∑ i ∈ samples, (pairs i).upperEnvelope reading) ≤ (∑ i ∈ samples, (pairs i).upperEnvelope bestHigh) := by
  let slots := samples ×ˢ (Finset.univ : Finset Bool)
  have sampleOfSlot (p : ι × Bool) (member : p ∈ slots) : p.1 ∈ samples :=
    (Finset.mem_product.mp member).1
  obtain ⟨bestLow, lowMember, _, _, _, _, lowBounds⟩ := finite_candidates_attain_extrema slots
    (fun p => ((pairs p.1).lowerPointPair p.2).1) (fun p => ((pairs p.1).lowerPointPair p.2).2)
    (fun p => |(pairs p.1).weight| / 2) candidates lowerMember upperMember allInside
    (fun p member => included p.1 (sampleOfSlot p member) p.2 _ (Or.inl rfl))
    (fun p member => included p.1 (sampleOfSlot p member) p.2 _ (Or.inr (Or.inl rfl)))
  obtain ⟨_, _, bestHigh, highMember, _, _, highBounds⟩ := finite_candidates_attain_extrema slots
    (fun p => ((pairs p.1).upperPointPair p.2).1) (fun p => ((pairs p.1).upperPointPair p.2).2)
    (fun p => |(pairs p.1).weight| / 2) candidates lowerMember upperMember allInside
    (fun p member => included p.1 (sampleOfSlot p member) p.2 _ (Or.inr (Or.inr (Or.inl rfl))))
    (fun p member => included p.1 (sampleOfSlot p member) p.2 _ (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨bestLow, lowMember, bestHigh, highMember, fun reading within => ⟨?_, ?_⟩⟩
  · simp only [interval_lower_sum_as_paired]
    exact sub_le_sub_right (lowBounds reading within).1 _
  · simp only [interval_upper_sum_as_paired]
    exact add_le_add_right (highBounds reading within).2 _


/-- Enclosing every pair of interval alternatives encloses the loss on the
two unions. An observation is shared across both forecasts and the bound
does not require the forecast alternatives to occur independently. -/
theorem interval_alternatives_loss_enclosed (oldAlternatives newAlternatives : Set ForecastInterval)
    (observation : ForecastInterval) {old new reading weight lower upper : ℝ}
    (oldAvailable : ∃ band ∈ oldAlternatives, band.Contains old)
    (newAvailable : ∃ band ∈ newAlternatives, band.Contains new)
    (observed : observation.Contains reading)
    (enclosed : ∀ oldBand ∈ oldAlternatives, ∀ newBand ∈ newAlternatives,
      ∀ y, observation.Contains y →
        lower ≤ (IntervalLossPair.mk oldBand newBand weight).lowerEnvelope y ∧
        (IntervalLossPair.mk oldBand newBand weight).upperEnvelope y ≤ upper) :
    lower ≤ weight * (|old - reading| - |new - reading|) ∧
      weight * (|old - reading| - |new - reading|) ≤ upper := by
  obtain ⟨oldBand, registeredOld, withinOld⟩ := oldAvailable
  obtain ⟨newBand, registeredNew, withinNew⟩ := newAvailable
  have outer := enclosed oldBand registeredOld newBand registeredNew reading observed
  have cell := (IntervalLossPair.mk oldBand newBand weight).encloses reading withinOld withinNew
  exact ⟨outer.1.trans cell.1, cell.2.trans outer.2⟩

end

end IntervalForecasts

end GeoLean.Statistics.SharedReadingAbsoluteLoss
