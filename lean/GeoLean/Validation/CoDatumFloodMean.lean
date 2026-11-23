import GeoLean.Validation.CoDatumFloodSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Area-weighted depth on one registered cell. The maximum is finite only
when every positive-area patch supplies the required depth endpoint. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open MeasureTheory
open scoped BigOperators ENNReal

def cellMean {ι : Type*} [Fintype ι] (range : ι → DepthRange) (area : ι → ℚ) : DepthRange :=
  let total := ∑ i, area i
  let lower := (∑ i, area i * (range i).lower) / total
  let upper := if ∀ i, (range i).upper.isSome then
    some ((∑ i, area i * (range i).upper.getD 0) / total) else none
  ⟨lower, upper⟩

private theorem lowerVolume {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (support : Set Ω) (depth : Ω → ℝ) (area lower : ℚ)
    (finite : μ support ≠ ∞) (exactArea : μ.real support = (area : ℝ))
    (measurable : MeasurableSet support) (integrable : IntegrableOn depth support μ)
    (bounds : ∀ point ∈ support, (lower : ℝ) ≤ depth point) :
    (area : ℝ) * (lower : ℝ) ≤ ∫ point in support, depth point ∂μ := by
  have ordered := setIntegral_mono_on (integrableOn_const finite) integrable measurable bounds
  simpa only [setIntegral_const, exactArea, smul_eq_mul] using ordered

private theorem upperVolume {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (support : Set Ω) (depth : Ω → ℝ) (area upper : ℚ)
    (finite : μ support ≠ ∞) (exactArea : μ.real support = (area : ℝ))
    (measurable : MeasurableSet support) (integrable : IntegrableOn depth support μ)
    (bounds : ∀ point ∈ support, depth point ≤ (upper : ℝ)) :
    (∫ point in support, depth point ∂μ) ≤ (area : ℝ) * (upper : ℝ) := by
  have ordered := setIntegral_mono_on integrable (integrableOn_const finite) measurable bounds
  simpa only [setIntegral_const, exactArea, smul_eq_mul] using ordered

theorem PatchCover.cell_mean_sound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {patch : ι → Set Ω} {cell : Set Ω} {area : ι → ℚ}
    (geometry : PatchCover μ patch cell area) (range : ι → DepthRange) (depth : Ω → ℝ)
    (available : ∀ i, IntegrableOn depth (patch i) μ)
    (positive : 0 < ∑ i, area i)
    (covered : ∀ i point, point ∈ patch i → (range i).Contains (depth point)) :
    (cellMean range area).Contains ((∫ point in cell, depth point ∂μ) / μ.real cell) := by
  have totalArea : μ.real cell = ∑ i, (area i : ℝ) := by
    rw [← geometry.covers, measureReal_iUnion_fintype geometry.disjoint geometry.measurable geometry.finite]
    simp only [geometry.exactArea]
  have totalVolume : (∫ point in cell, depth point ∂μ) = ∑ i, ∫ point in patch i, depth point ∂μ := by
    rw [← geometry.covers, integral_iUnion_fintype geometry.measurable geometry.disjoint available]
  have totalPositive : 0 < ∑ i, (area i : ℝ) := by exact_mod_cast positive
  constructor
  · simp only [cellMean, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, totalArea, totalVolume]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => lowerVolume μ (patch i) depth (area i) (range i).lower
        (geometry.finite i) (geometry.exactArea i) (geometry.measurable i) (available i)
        (fun point member => (covered i point member).1))
      totalPositive.le
  · intro endpoint present
    change (if ∀ i, (range i).upper.isSome then
      some ((∑ i, area i * (range i).upper.getD 0) / ∑ i, area i) else none) = some endpoint at present
    split at present
    · rename_i completed
      have exactEndpoint (i : ι) : (range i).upper = some ((range i).upper.getD 0) := by
        have supported := completed i
        cases h : (range i).upper <;> simp [h] at supported ⊢
      injection present with exact
      subst endpoint
      simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_mul, totalArea, totalVolume]
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => upperVolume μ (patch i) depth (area i) ((range i).upper.getD 0)
          (geometry.finite i) (geometry.exactArea i) (geometry.measurable i) (available i)
          (fun point member => (covered i point member).2 _ (exactEndpoint i)))
        totalPositive.le
    · contradiction

#print axioms PatchCover.cell_mean_sound

end GeoLean.Validation.CoDatumFloodObservation
