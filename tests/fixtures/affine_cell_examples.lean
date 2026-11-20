import GeoLean.FEM.AffinePiola
namespace GeoLean.AffineExamples
open GeoLean.FEM.SimplexIntegration MeasureTheory
open scoped ContDiff
noncomputable section

def vertices2 : Fin 3 → Fin 2 → ℚ := ![![4,-1],![6,-1],![5,2]]
def reflectedVertices : Fin 3 → Fin 2 → ℚ := ![![4,-1],![2,-1],![5,2]]
def vertices3 : Fin 4 → Fin 3 → ℚ := ![![1,2,-1],![3,2,-1],![2,5,-1],![1,3,3]]

theorem nondegenerate2 : (rationalEdges vertices2).det ≠ 0 := by
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,rationalEdges,vertices2,Matrix.det_fin_two]
theorem nondegenerateReflected : (rationalEdges reflectedVertices).det ≠ 0 := by
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,rationalEdges,reflectedVertices,Matrix.det_fin_two]
theorem nondegenerate3 : (rationalEdges vertices3).det ≠ 0 := by
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,rationalEdges,vertices3,Matrix.det_fin_three]

def triangle : Cell 2 := Cell.ofRationalVertices vertices2 nondegenerate2
def reflected : Cell 2 := Cell.ofRationalVertices reflectedVertices nondegenerateReflected
def tetrahedron : Cell 3 := Cell.ofRationalVertices vertices3 nondegenerate3

theorem edge2 : triangle.edge=!![2,1;0,3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,triangle,Cell.ofRationalVertices,Cell.ofVertices,edgeFromVertices,realVertices,vertices2]

theorem edge3 : tetrahedron.edge=!![2,1,0;0,3,1;0,0,4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,tetrahedron,Cell.ofRationalVertices,Cell.ofVertices,edgeFromVertices,realVertices,vertices3]

theorem jacobian2 : triangle.jacobian=6 := by
  rw [Cell.jacobian,edge2]
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Matrix.det_fin_two]

theorem jacobian3 : tetrahedron.jacobian=24 := by
  rw [Cell.jacobian,edge3]
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Matrix.det_fin_three]

theorem source_vertices_preserved (i : Fin 3) : triangle.vertex i=realVertices vertices2 i :=
  Cell.ofRationalVertices_vertex _ _ _

theorem triangle_volume : volume.real triangle.domain=3 := by
  rw [Cell.volume,jacobian2]
  norm_num

theorem tetrahedron_volume : volume.real tetrahedron.domain=4 := by
  rw [Cell.volume,jacobian3]
  norm_num

theorem reflected_volume_positive : volume.real reflected.domain=3 := by
  unfold reflected
  rw [Cell.volume,Cell.rational_jacobian]
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,rationalJacobian,rationalEdges,reflectedVertices,Matrix.det_fin_two]

theorem mapped_point : triangle.map ![1,2]=![8,5] := by
  rw [Cell.map_apply,edge2]
  ext i
  fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,triangle,Cell.ofRationalVertices,Cell.ofVertices,realVertices,vertices2,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem inverse_point : triangle.inverse ![8,5]=![1,2] := by
  rw [← mapped_point,Cell.inverse_map]

def output : Coordinates 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 0+(2 : ℝ) • ContinuousLinearMap.proj 1

theorem output_gradient (y : Coordinates 2) : cartesianGradient output y=![1,2] := by
  ext i
  fin_cases i <;> simp [cartesianGradient,coordinateDerivative,ContinuousLinearMap.fderiv,output]

theorem sheared_gradient (x : Coordinates 2) :
    cartesianGradient (fun z => output (triangle.map z)) x=![2,7] := by
  rw [triangle.gradient_chain x output.differentiableAt,output_gradient,edge2]
  ext i
  fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem piola_flux2 (x : Coordinates 2) :
    triangle.pushFlux (fun _ => ![2,3]) (triangle.map x)=![7/6,3/2] := by
  simp only [Cell.pushFlux,Cell.inverse_map]
  rw [jacobian2,Cell.linear_apply,edge2]
  ext i
  fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem piola_flux3 (x : Coordinates 3) :
    tetrahedron.pushFlux (fun _ => ![1,2,3]) (tetrahedron.map x)=![1/6,3/8,1/2] := by
  simp only [Cell.pushFlux,Cell.inverse_map]
  rw [jacobian3,Cell.linear_apply,edge3]
  ext i
  fin_cases i <;> norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem physical_conormal2 : triangle.conormal (referenceBottomNormal 0)=covector ![-3,1] := by
  symm
  apply (triangle.conormal_characterization _ _).mpr
  intro j
  fin_cases j <;> rw [Cell.linear_apply,edge2,jacobian2] <;>
    norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,covector_apply,referenceBottomNormal_apply,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_succ]

theorem physical_conormal3 : tetrahedron.conormal (referenceBottomNormal 0)=covector ![-12,4,-1] := by
  symm
  apply (tetrahedron.conormal_characterization _ _).mpr
  intro j
  fin_cases j <;> rw [Cell.linear_apply,edge3,jacobian3] <;>
    norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,covector_apply,referenceBottomNormal_apply,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_succ]

theorem preserved_trace (x : Coordinates 3) :
    tetrahedron.conormal (referenceBottomNormal 0)
      (tetrahedron.pushFlux (fun _ => ![1,2,3]) (tetrahedron.map x)) = -1 := by
  rw [Cell.conormal_pairing]
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,referenceBottomNormal_apply]

def coefficients : Fin 3 → ℚ := ![1,-3,2]
def powers : Fin 3 → Fin 2 → Nat := ![![0,0],![1,0],![0,1]]
def heights : Fin 3 → Nat := fun _ => 0

theorem reference_squared_moment : squaredMoment coefficients powers heights=(3/4 : ℚ) := by
  norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,squaredMoment,polynomialMoment,rationalMoment,coefficients,powers,heights,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem physical_polynomial_square :
    (∫ y in triangle.domain,(polynomialValue coefficients powers heights (triangle.inverse y))^2)=(9/2 : ℝ) := by
  rw [Cell.polynomial_square,jacobian2,reference_squared_moment]
  norm_num

theorem physical_l2_bound :
    Real.sqrt (∫ y in triangle.domain,(polynomialValue coefficients powers heights (triangle.inverse y))^2) ≤ 3 := by
  have bound := rational_cell_l2_bound vertices2 nondegenerate2 coefficients powers heights (3 : ℚ)
    (by norm_num) (by rw [reference_squared_moment];norm_num [Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,rationalJacobian,rationalEdges,vertices2,Matrix.det_fin_two])
  simpa using bound

theorem actual_physical_green (q : Coordinates 3 → Coordinates 3) (f : Coordinates 3 → ℝ)
    (smooth : ContDiff ℝ 1 q) (scalar : ContDiff ℝ 1 f) :
    (∫ y in tetrahedron.domain,fderiv ℝ f y (tetrahedron.pushFlux q y)+tetrahedron.pushDivergence q y*f y) =
      ∑ i : Fin 3,((∫ x in reference 2,f (tetrahedron.map (topFace i x))*q (topFace i x) i)-
        (∫ x in reference 2,f (tetrahedron.map (bottomFace i x))*q (bottomFace i x) i)) :=
  tetrahedron.piola_green smooth scalar


theorem scaled_divergence2 (x : Coordinates 2) :
    triangle.pushDivergence (fun z => z) (triangle.map x)=(1/3 : ℝ) := by
  rw [Cell.pushDivergence,Cell.inverse_map,divergence_id,jacobian2]
  norm_num

#print axioms scaled_divergence2
#print axioms nondegenerate2
#print axioms nondegenerateReflected
#print axioms nondegenerate3
#print axioms edge2
#print axioms edge3
#print axioms jacobian2
#print axioms jacobian3
#print axioms source_vertices_preserved
#print axioms triangle_volume
#print axioms tetrahedron_volume
#print axioms reflected_volume_positive
#print axioms mapped_point
#print axioms inverse_point
#print axioms output_gradient
#print axioms sheared_gradient
#print axioms piola_flux2
#print axioms piola_flux3
#print axioms physical_conormal2
#print axioms physical_conormal3
#print axioms preserved_trace
#print axioms reference_squared_moment
#print axioms physical_polynomial_square
#print axioms physical_l2_bound
#print axioms actual_physical_green
end
end GeoLean.AffineExamples
