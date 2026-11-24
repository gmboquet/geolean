import GeoLean.Minerals.R01.GradeTonnage

/-! Selected disjoint intervals represent a single synthetic cross section.
The first block certainly qualifies, the second straddles the cutoff and the
third is below it. -/
namespace GeoLean.MineralsR01GradeFixture

open GeoLean.Minerals.R01.GradeTonnage

def first : Block := ⟨"block-A", "assay-A", ⟨"bench", ⟨0, 2⟩⟩, 2⟩
def second : Block := ⟨"block-B", "assay-B", ⟨"bench", ⟨2, 5⟩⟩, 1⟩
def third : Block := ⟨"block-C", "assay-C", ⟨"bench", ⟨5, 6⟩⟩, 3⟩
def scope : Scope := ⟨"bench", 3, 1 / 5, [first, second, third]⟩

def rowA : Row := ⟨first, ⟨"assay-A", first.support, ⟨1 / 4, 1 / 3⟩⟩⟩
def rowB : Row := ⟨second, ⟨"assay-B", second.support, ⟨1 / 10, 1 / 4⟩⟩⟩
def rowC : Row := ⟨third, ⟨"assay-C", third.support, ⟨0, 1 / 10⟩⟩⟩
def rows : List Row := [rowA, rowB, rowC]

def report : Bounds := ⟨⟨12, 21⟩, ⟨3, 25 / 4⟩⟩

theorem exact_ore_and_metal_bounds : accepts scope rows report = true := by
  decide +kernel

theorem every_joint_grade_is_covered (grades : List ℚ)
    (within : List.Forall₂ (fun row grade => row.assay.grade.Contains grade) rows grades) :
    report.Covers (actualStock scope rows grades) :=
  (checkedGradeTonnage exact_ore_and_metal_bounds).2.2.2 grades within

theorem at_cutoff_includes_the_whole_selected_block :
    actualStock scope rows [1 / 4, 1 / 5, 1 / 10] = ⟨21, 24 / 5⟩ := by decide +kernel

#print axioms exact_ore_and_metal_bounds
#print axioms every_joint_grade_is_covered
#print axioms at_cutoff_includes_the_whole_selected_block

end GeoLean.MineralsR01GradeFixture
