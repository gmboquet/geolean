import GeoLean.Validation.CoDatumFloodCensoring
import Mathlib.MeasureTheory.Measure.Real

/-! Wet area is measured on the registered patch. A straddling or
unobserved depth leaves the corresponding area between zero and the
original full patch area. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open MeasureTheory
open scoped ENNReal
open SharedSystematicConsistency (Band realBand)

def wetSupport {Ω : Type*} (support : Set Ω) (depth : Ω → ℝ) (threshold : ℚ) : Set Ω :=
  support ∩ {point | (threshold : ℝ) ≤ depth point}

private def upperWetArea (upper : Option ℚ) (threshold area : ℚ) : ℚ :=
  match upper with
  | none => area
  | some bound => if bound < threshold then 0 else area

def DepthRange.wetArea (range : DepthRange) (threshold area : ℚ) : Band :=
  (if threshold ≤ range.lower then area else 0, upperWetArea range.upper threshold area)

/-- The whole patch can be credited only when its depth enclosure suffices.
The proof uses true wet area and allows depth variation within a patch. -/
theorem DepthRange.wet_area_sound {Ω : Type*} [MeasurableSpace Ω] (range : DepthRange)
    (μ : Measure Ω) (support : Set Ω) (depth : Ω → ℝ) (threshold area : ℚ)
    (finite : μ support ≠ ∞) (exactArea : μ.real support = (area : ℝ))
    (enclosed : ∀ point ∈ support, range.Contains (depth point)) :
    μ.real (wetSupport support depth threshold) ∈ realBand (range.wetArea threshold area) := by
  have included : wetSupport support depth threshold ⊆ support := Set.inter_subset_left
  have noMore : μ.real (wetSupport support depth threshold) ≤ (area : ℝ) :=
    (measureReal_mono included finite).trans_eq exactArea
  constructor
  · change ((if threshold ≤ range.lower then area else 0 : ℚ) : ℝ) ≤ _
    split
    · rename_i certain
      have enough : (threshold : ℝ) ≤ (range.lower : ℝ) := by exact_mod_cast certain
      have full : wetSupport support depth threshold = support := by
        apply Set.Subset.antisymm included
        intro point present
        exact ⟨present, enough.trans (enclosed point present).1⟩
      rw [full, exactArea]
    · simpa only [Rat.cast_zero] using
        (measureReal_nonneg (μ := μ) (s := wetSupport support depth threshold))
  · change _ ≤ (upperWetArea range.upper threshold area : ℝ)
    cases exact : range.upper with
    | none => simpa only [exact, upperWetArea] using noMore
    | some maximum =>
      simp only [upperWetArea]
      split
      · rename_i dry
        have below : (maximum : ℝ) < (threshold : ℝ) := by exact_mod_cast dry
        have empty : wetSupport support depth threshold = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro point wet
          exact not_lt_of_ge wet.2 (((enclosed point wet.1).2 maximum exact).trans_lt below)
        rw [empty, measureReal_empty, Rat.cast_zero]
      · exact noMore

theorem DepthRange.missing_extent {threshold area : ℚ} (positive : 0 < threshold) :
    (⟨0, none⟩ : DepthRange).wetArea threshold area = (0, area) := by
  simp [DepthRange.wetArea, upperWetArea, not_le.mpr positive]

#print axioms DepthRange.wet_area_sound
#print axioms DepthRange.missing_extent

end GeoLean.Validation.CoDatumFloodObservation
