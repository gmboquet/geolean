import GeoLean.Statistics.WeightedCategoryArea

/-!
# Hobday et al. (2016), spatial extent in Table 2

Area and coastal length sum over nonoverlapping ocean cells and
coastline segments with an active marine heatwave, respectively.
Cells carry area in km² and segments carry length in km. The grid,
coastline and per-location daily event membership are source inputs.
-/

namespace GeoLean.Climate.Hobday2016SpatialExtent

open GeoLean.Statistics.WeightedCategoryArea

theorem extent_abs_sub_le {Cell Coast : Type*} [Fintype Cell] [Fintype Coast]
    (area : Cell → ℝ) (length : Coast → ℝ)
    (cellEvent cellReference : Cell → Bool) (coastEvent coastReference : Coast → Bool)
    (harea : ∀ cell, 0 ≤ area cell) (hlength : ∀ segment, 0 ≤ length segment) :
    |areaOf area cellEvent true - areaOf area cellReference true| ≤
        disagreementArea area cellEvent cellReference ∧
      |areaOf length coastEvent true - areaOf length coastReference true| ≤
        disagreementArea length coastEvent coastReference :=
  ⟨area_abs_sub_le area cellEvent cellReference true harea,
    area_abs_sub_le length coastEvent coastReference true hlength⟩

#print axioms extent_abs_sub_le

end GeoLean.Climate.Hobday2016SpatialExtent
