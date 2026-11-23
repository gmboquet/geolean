import GeoLean.Validation.CoDatumFloodExtent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Exact aggregation over physically disjoint registered support. The
source checks later bind each index to its observed patch and nominal area. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open MeasureTheory
open scoped BigOperators ENNReal
open SharedSystematicConsistency (Band realBand)

structure PatchCover {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (patch : ι → Set Ω) (domain : Set Ω) (area : ι → ℚ) : Prop where
  covers : (⋃ i, patch i) = domain
  disjoint : Pairwise (fun i j => Disjoint (patch i) (patch j))
  measurable : ∀ i, MeasurableSet (patch i)
  finite : ∀ i, μ (patch i) ≠ ∞
  exactArea : ∀ i, μ.real (patch i) = (area i : ℝ)

def extentBand {ι : Type*} [Fintype ι] (range : ι → DepthRange) (area : ι → ℚ)
    (threshold : ℚ) : Band :=
  (∑ i, ((range i).wetArea threshold (area i)).1, ∑ i, ((range i).wetArea threshold (area i)).2)

private theorem covered_wet {Ω ι : Type*} {patch : ι → Set Ω} {domain : Set Ω}
    (covers : (⋃ i, patch i) = domain) (depth : Ω → ℝ) (threshold : ℚ) :
    (⋃ i, wetSupport (patch i) depth threshold) = wetSupport domain depth threshold := by
  rw [← covers]
  ext point
  simp only [Set.mem_iUnion, wetSupport, Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨fun ⟨i, inside, wet⟩ => ⟨⟨i, inside⟩, wet⟩,
    fun ⟨⟨i, inside⟩, wet⟩ => ⟨i, inside, wet⟩⟩

theorem PatchCover.extent_sound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    {patch : ι → Set Ω} {domain : Set Ω} {area : ι → ℚ}
    (geometry : PatchCover μ patch domain area) (range : ι → DepthRange)
    (depth : Ω → ℝ) (measured : Measurable depth) (threshold : ℚ)
    (covered : ∀ i point, point ∈ patch i → (range i).Contains (depth point)) :
    μ.real (wetSupport domain depth threshold) ∈ realBand (extentBand range area threshold) := by
  let wet := fun i => wetSupport (patch i) depth threshold
  have included (i : ι) : wet i ⊆ patch i := Set.inter_subset_left
  have separate : Pairwise (fun i j => Disjoint (wet i) (wet j)) := by
    intro i j different
    exact (geometry.disjoint different).mono (included i) (included j)
  have measurable (i : ι) : MeasurableSet (wet i) :=
    (geometry.measurable i).inter (measurableSet_le measurable_const measured)
  have finite (i : ι) : μ (wet i) ≠ ∞ :=
    ((measure_mono (included i)).trans_lt (lt_top_iff_ne_top.mpr (geometry.finite i))).ne
  have sum := measureReal_iUnion_fintype (μ := μ) separate measurable finite
  rw [covered_wet geometry.covers depth threshold] at sum
  have locally (i : ι) := (range i).wet_area_sound μ (patch i) depth threshold (area i)
    (geometry.finite i) (geometry.exactArea i) (covered i)
  simp only [realBand, extentBand, Rat.cast_sum, Set.mem_Icc, sum]
  exact ⟨Finset.sum_le_sum (fun i _ => (locally i).1), Finset.sum_le_sum (fun i _ => (locally i).2)⟩

#print axioms PatchCover.extent_sound

end GeoLean.Validation.CoDatumFloodObservation
