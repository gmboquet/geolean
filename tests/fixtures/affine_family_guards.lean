import GeoLean.Proof.Source

namespace GeoLean.AffineFamilyGuards
open GeoLean.General GeoLean.General.AffineFamily GeoLean.Statistics

def operator : LinearSystem.CSR := ⟨2,[0,2,4],[0,1,0,1],[2,1,-1,2]⟩
def model : Model := ⟨operator,[[1,0],[0,1]],[⟨1,1⟩,⟨-1/2,1/2⟩],⟨0,[-1,2]⟩,.difference ⟨1,0,0,0,0,0,0⟩⟩
def family : Claim := ⟨model,[[39/100,1/5],[-1/5,39/100]],3/200⟩
def coefficients : List LinearSystem.Claim := [family.basis ⟨0,by decide⟩ (1/100),family.basis ⟨1,by decide⟩ (1/100)]
def statistics : BoundedIIDSource.Claim := ⟨1000,-21/40,109/200,9/200,3/50,21/200,1/20⟩
def composed : AffineMean.Claim := ⟨family,statistics⟩

theorem correct_family : Compatible family coefficients := by decide +kernel
theorem coordinate_underbudget : ¬ Compatible {family with radius := 1/100} coefficients := by decide +kernel
theorem missing_coefficient : ¬ Compatible family (coefficients.take 1) := by decide +kernel
theorem wrong_order : ¬ Compatible family coefficients.reverse := by decide +kernel
theorem wrong_original_operator : ¬ Compatible {family with model := {model with operator := {operator with values := [3,1,-1,2]}}} coefficients := by decide +kernel
theorem wrong_rhs : ¬ Compatible {family with model := {model with rhs := [[1,0],[1,1]]}} coefficients := by decide +kernel
theorem wrong_candidates : ¬ Compatible {family with candidates := [[1,0],[-1/5,39/100]]} coefficients := by decide +kernel
theorem widened_box_underbudget : ¬ Compatible {family with model := {model with box := [⟨1,1⟩,⟨-1/2,2⟩]}} coefficients := by decide +kernel
theorem empty_box : ¬ Compatible {family with model := {model with box := [⟨1,1⟩,⟨1,0⟩]}} coefficients := by decide +kernel
theorem correct_composition : AffineMean.Compatible composed := by decide +kernel
theorem qoi_underbudget : ¬ AffineMean.Compatible {composed with statistics := {statistics with numericalError := 1/100}} := by decide +kernel
theorem lower_support_mismatch : ¬ AffineMean.Compatible {composed with statistics := {statistics with lower := -1/2}} := by decide +kernel
theorem upper_support_mismatch : ¬ AffineMean.Compatible {composed with statistics := {statistics with upper := 1/2}} := by decide +kernel
theorem offset_added_once : family.reportLower = -12/25 ∧ family.reportUpper = 1/2 := by decide +kernel
theorem displayed_zero_error_rejected : family.qoiRadius ≠ 0 := by decide +kernel
theorem bool_dimension_rejected : AffineFamilySource.dimension? (.array [.bool true,.integer 0,.integer 0,.integer 0,.integer 0,.integer 0,.integer 0]) = none := by decide +kernel
theorem oversized_dimension_rejected : AffineFamilySource.dimension? (.array [.integer 128,.integer 0,.integer 0,.integer 0,.integer 0,.integer 0,.integer 0]) = none := by decide +kernel

#print axioms correct_family
#print axioms coordinate_underbudget
#print axioms missing_coefficient
#print axioms wrong_order
#print axioms wrong_original_operator
#print axioms wrong_rhs
#print axioms wrong_candidates
#print axioms widened_box_underbudget
#print axioms empty_box
#print axioms correct_composition
#print axioms qoi_underbudget
#print axioms lower_support_mismatch
#print axioms upper_support_mismatch
#print axioms offset_added_once
#print axioms displayed_zero_error_rejected
#print axioms bool_dimension_rejected
#print axioms oversized_dimension_rejected
end GeoLean.AffineFamilyGuards
