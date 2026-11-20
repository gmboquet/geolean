import GeoLean.FEM.SimplexPolynomial
namespace GeoLean.SimplexExamples
open GeoLean.FEM.SimplexIntegration MeasureTheory
open scoped ContDiff
noncomputable section

theorem triangle_volume : volume.real (reference 2)=(1/2 : ℝ) := by
  rw [reference_volume]
  norm_num

theorem tetrahedron_volume : volume.real (reference 3)=(1/6 : ℝ) := by
  rw [reference_volume]
  norm_num

theorem triangle_mixed_moment : monomialMoment ![1,1] 0=(1/24 : ℝ) := by
  rw [monomialMoment_formula]
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem tetrahedron_mixed_moment : monomialMoment ![1,1,0] 0=(1/120 : ℝ) := by
  rw [monomialMoment_formula]
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem height_square_moment : monomialMoment (fun _ : Fin 2 => 0) 2=(1/12 : ℝ) := by
  rw [monomialMoment_formula]
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem triangle_green (f g : Coordinates 2 → ℝ) (first : ContDiff ℝ 1 f) (second : ContDiff ℝ 1 g) :
    (∫ z in reference 2,f z*coordinateDerivative g 0 z) =
      (∫ x in reference 1,f (topFace 0 x)*g (topFace 0 x))-
      (∫ x in reference 1,f (bottomFace 0 x)*g (bottomFace 0 x))-
      (∫ z in reference 2,coordinateDerivative f 0 z*g z) := green _ first second

theorem tetrahedron_gauss (q : Coordinates 3 → Coordinates 3) (smooth : ContDiff ℝ 1 q) :
    (∫ z in reference 3,divergence q z) =
      ∑ i : Fin 3,((∫ x in reference 2,q (topFace i x) i)-
        (∫ x in reference 2,q (bottomFace i x) i)) := gauss smooth

def triCoefficients : Fin 3 → ℚ := ![1,-3,2]
def triPowers : Fin 3 → Fin 2 → Nat := ![![0,0],![1,0],![0,1]]
def triHeights : Fin 3 → Nat := fun _ => 0

theorem triangle_polynomial_integral :
    (∫ x in reference 2,polynomialValue triCoefficients triPowers triHeights x)=(1/3 : ℝ) := by
  rw [← polynomialMoment_cast]
  norm_num [polynomialMoment,rationalMoment,triCoefficients,triPowers,triHeights,
    Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem triangle_polynomial_square : squaredMoment triCoefficients triPowers triHeights=(3/4 : ℚ) := by
  norm_num [squaredMoment,polynomialMoment,rationalMoment,triCoefficients,triPowers,triHeights,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem triangle_local_l2_bound :
    Real.sqrt (∫ x in reference 2,(polynomialValue triCoefficients triPowers triHeights x)^2) ≤ 1 := by
  have bound := polynomial_l2_bound triCoefficients triPowers triHeights (1 : ℚ)
    (by norm_num) (by rw [triangle_polynomial_square];norm_num)
  simpa using bound

def tetraCoefficients : Fin 4 → ℚ := fun _ => 1
def tetraPowers : Fin 4 → Fin 3 → Nat := ![![0,0,0],![1,0,0],![0,1,0],![0,0,1]]
def tetraHeights : Fin 4 → Nat := fun _ => 0

theorem tetrahedron_polynomial_square :
    squaredMoment tetraCoefficients tetraPowers tetraHeights=(31/60 : ℚ) := by
  norm_num [squaredMoment,polynomialMoment,rationalMoment,tetraCoefficients,tetraPowers,tetraHeights,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem tetrahedron_local_l2_bound :
    Real.sqrt (∫ x in reference 3,(polynomialValue tetraCoefficients tetraPowers tetraHeights x)^2) ≤ 1 := by
  have bound := polynomial_l2_bound tetraCoefficients tetraPowers tetraHeights (1 : ℚ)
    (by norm_num) (by rw [tetrahedron_polynomial_square];norm_num)
  simpa using bound

def positiveCoefficients : Fin 2 → ℚ := ![1,1]
def positivePowers : Fin 2 → Fin 2 → Nat := ![![0,0],![1,0]]
def positiveHeights : Fin 2 → Nat := fun _ => 0

theorem cross_terms_are_present :
    squaredMoment positiveCoefficients positivePowers positiveHeights=(11/12 : ℚ) := by
  norm_num [squaredMoment,polynomialMoment,rationalMoment,positiveCoefficients,positivePowers,positiveHeights,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem missing_bottom_facet_is_false :
    ¬ (∫ z in reference 2,(1 : ℝ)*coordinateDerivative (fun _ : Coordinates 2 => (1 : ℝ)) 0 z) =
      (∫ x in reference 1,(1 : ℝ)) := by
  simp [coordinateDerivative,reference_volume]

#print axioms triangle_volume
#print axioms tetrahedron_volume
#print axioms triangle_mixed_moment
#print axioms tetrahedron_mixed_moment
#print axioms height_square_moment
#print axioms triangle_green
#print axioms tetrahedron_gauss
#print axioms triangle_polynomial_integral
#print axioms triangle_polynomial_square
#print axioms triangle_local_l2_bound
#print axioms tetrahedron_polynomial_square
#print axioms tetrahedron_local_l2_bound
#print axioms cross_terms_are_present
#print axioms missing_bottom_facet_is_false
end
end GeoLean.SimplexExamples
