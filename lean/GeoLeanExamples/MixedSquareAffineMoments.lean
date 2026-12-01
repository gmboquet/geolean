import GeoLean.FEM.MixedSquareAffineMoments
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The same Cartesian field must use different reference coefficients on
the translated and rotated right triangle. -/
namespace GeoLeanExamples.MixedSquareAffineMoments

open GeoLean.FEM.MixedSquareAffineMoments

def physicalIdentity : Coefficients := fun _ => ![![0,1,0],![0,0,1]]
def fixedWeights : Coefficients := constant (fun _ => ![1,2])

theorem physical_square_moment : normMoment (ofPhysical physicalIdentity) = 2/3 := by decide +kernel
theorem physical_weighted_moment : pairMoment (ofPhysical physicalIdentity) fixedWeights = 3/2 := by decide +kernel
theorem untranslated_right_cell_refused : normMoment physicalIdentity ≠ 2/3 := by decide +kernel

#print axioms physical_square_moment
#print axioms physical_weighted_moment
#print axioms untranslated_right_cell_refused

end GeoLeanExamples.MixedSquareAffineMoments
