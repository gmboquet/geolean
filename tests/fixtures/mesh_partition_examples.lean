import GeoLean.FEM.MeshPartition
namespace GeoLean.MeshExamples
open GeoLean.FEM.SimplexIntegration MeasureTheory
noncomputable section

def upperVertices : Fin 3 → Fin 2 → ℚ := ![![0,0],![2,0],![0,1]]
def lowerVertices : Fin 3 → Fin 2 → ℚ := ![![0,0],![2,0],![0,-3]]

theorem upper_nondegenerate : (rationalEdges upperVertices).det ≠ 0 := by
  norm_num [rationalEdges,upperVertices,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem lower_nondegenerate : (rationalEdges lowerVertices).det ≠ 0 := by
  norm_num [rationalEdges,lowerVertices,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

def upper : Cell 2 := Cell.ofRationalVertices upperVertices upper_nondegenerate
def lower : Cell 2 := Cell.ofRationalVertices lowerVertices lower_nondegenerate

def rationalSeparation : RationalSeparation upperVertices lowerVertices where
  normal := ![0,-1]
  nonzero := ⟨1,by norm_num⟩
  level := 0
  left_vertices j := by
    fin_cases j <;> norm_num [upperVertices,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  right_vertices j := by
    fin_cases j <;> norm_num [lowerVertices,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

def separation : CellSeparation upper lower :=
  rationalSeparation.toReal upper_nondegenerate lower_nondegenerate

def mesh : SeparatedMesh 2 2 := SeparatedMesh.ofTwo upper lower separation

theorem unequal_height_overlap_null : (volume : Measure (Coordinates 2)) (upper.domain ∩ lower.domain)=0 :=
  separation.overlap_null

theorem shared_origin_upper : (0 : Coordinates 2) ∈ upper.domain := by
  refine ⟨0,?_,?_⟩
  · simp [reference]
  · rw [Cell.map_apply]
    ext i
    fin_cases i <;> simp [upper,Cell.ofRationalVertices,Cell.ofVertices,realVertices,upperVertices]

theorem shared_origin_lower : (0 : Coordinates 2) ∈ lower.domain := by
  refine ⟨0,?_,?_⟩
  · simp [reference]
  · rw [Cell.map_apply]
    ext i
    fin_cases i <;> simp [lower,Cell.ofRationalVertices,Cell.ofVertices,realVertices,lowerVertices]

theorem closed_cells_are_not_disjoint : ¬Disjoint upper.domain lower.domain := by
  intro disjoint
  exact Set.disjoint_left.mp disjoint shared_origin_upper shared_origin_lower

theorem upper_area : volume.real upper.domain=1 := by
  unfold upper
  rw [Cell.volume,Cell.rational_jacobian]
  norm_num [rationalJacobian,rationalEdges,upperVertices,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem lower_area : volume.real lower.domain=3 := by
  unfold lower
  rw [Cell.volume,Cell.rational_jacobian]
  norm_num [rationalJacobian,rationalEdges,lowerVertices,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem mesh_area : volume.real mesh.domain=4 := by
  have result := mesh.integral_sum (fun _ => (1 : ℝ)) (fun i =>
    continuous_const.continuousOn.integrableOn_compact (mesh.cell i).domain_compact)
  norm_num [integral_const,measureReal_restrict_apply_univ,mesh,SeparatedMesh.ofTwo,
    Fin.sum_univ_succ,upper_area,lower_area] at result ⊢
  exact result

def residuals : Fin 2 → Coordinates 2 → ℝ := fun i _ => if i=0 then 2 else -1

theorem local_residual_square_integrable (i : Fin 2) :
    IntegrableOn (fun y => (residuals i y)^2) (mesh.cell i).domain := by
  unfold residuals
  exact continuous_const.continuousOn.integrableOn_compact (mesh.cell i).domain_compact

theorem assembled_residual_squared : (∫ y in mesh.domain,(mesh.field residuals y)^2)=7 := by
  rw [mesh.field_comp_integral residuals (fun v => v^2) local_residual_square_integrable]
  norm_num [residuals,mesh,SeparatedMesh.ofTwo,Fin.sum_univ_succ,
    integral_const,measureReal_restrict_apply_univ,upper_area,lower_area]

theorem assembled_residual_l2 : Real.sqrt (∫ y in mesh.domain,(mesh.field residuals y)^2) ≤ 3 := by
  rw [assembled_residual_squared]
  apply Real.sqrt_le_iff.mpr
  norm_num

theorem assembled_bound_recipe : Real.sqrt (∫ y in mesh.domain,(mesh.field residuals y)^2) ≤ 3 := by
  apply mesh.field_l2_bound residuals local_residual_square_integrable 3 (by norm_num)
  rw [← mesh.field_comp_integral residuals (fun v => v^2) local_residual_square_integrable,
    assembled_residual_squared]
  norm_num

theorem assembled_agrees_upper_ae :
    mesh.field residuals =ᵐ[volume.restrict upper.domain] (fun _ => (2 : ℝ)) :=
  mesh.field_ae_cell residuals 0

theorem seam_value : mesh.field residuals (0 : Coordinates 2)=1 := by
  norm_num [SeparatedMesh.field,mesh,SeparatedMesh.ofTwo,residuals,Fin.sum_univ_succ,
    Set.indicator_of_mem shared_origin_upper,Set.indicator_of_mem shared_origin_lower]

def coefficients : Fin 2 → Fin 2 → ℚ := fun _ => ![1,-3]
def powers : Fin 2 → Fin 2 → Fin 2 → Nat := fun _ => ![![0,0],![1,0]]
def heights : Fin 2 → Fin 2 → Nat := fun _ _ => 0

theorem polynomial_squared_moment (i : Fin 2) :
    squaredMoment (coefficients i) (powers i) (heights i)=(1/4 : ℚ) := by
  norm_num [squaredMoment,polynomialMoment,rationalMoment,coefficients,powers,heights,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Fin.prod_univ_succ]

theorem assembled_polynomial_square :
    (∫ y in mesh.domain,(mesh.polynomialField coefficients powers heights y)^2)=2 := by
  rw [mesh.polynomial_field_square]
  simp_rw [polynomial_squared_moment]
  norm_num [mesh,SeparatedMesh.ofTwo,Fin.sum_univ_succ,upper,lower,Cell.rational_jacobian,
    rationalJacobian,rationalEdges,upperVertices,lowerVertices,Matrix.det_fin_two,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem assembled_polynomial_bound :
    Real.sqrt (∫ y in mesh.domain,(mesh.polynomialField coefficients powers heights y)^2) ≤ 2 := by
  apply mesh.polynomial_field_l2_bound coefficients powers heights 2 (by norm_num)
  rw [← mesh.polynomial_field_square coefficients powers heights,assembled_polynomial_square]
  norm_num

def topVertices : Fin 4 → Fin 3 → ℚ := ![![0,0,0],![2,0,0],![0,3,0],![0,0,1]]
def bottomVertices : Fin 4 → Fin 3 → ℚ := ![![0,0,0],![2,0,0],![0,3,0],![0,0,-4]]

theorem top_nondegenerate : (rationalEdges topVertices).det ≠ 0 := by
  norm_num [rationalEdges,topVertices,Matrix.det_fin_three,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
theorem bottom_nondegenerate : (rationalEdges bottomVertices).det ≠ 0 := by
  norm_num [rationalEdges,bottomVertices,Matrix.det_fin_three,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

def top : Cell 3 := Cell.ofRationalVertices topVertices top_nondegenerate
def bottom : Cell 3 := Cell.ofRationalVertices bottomVertices bottom_nondegenerate

def separation3 : RationalSeparation topVertices bottomVertices where
  normal := ![0,0,-1]
  nonzero := ⟨2,by norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]⟩
  level := 0
  left_vertices j := by
    fin_cases j <;> norm_num [topVertices,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  right_vertices j := by
    fin_cases j <;> norm_num [bottomVertices,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

def mesh3 : SeparatedMesh 3 2 := SeparatedMesh.ofTwo top bottom
  (separation3.toReal top_nondegenerate bottom_nondegenerate)

theorem tetrahedra_overlap_null : (volume : Measure (Coordinates 3)) (top.domain ∩ bottom.domain)=0 :=
  (separation3.toReal top_nondegenerate bottom_nondegenerate).overlap_null

theorem tetrahedra_volume : volume.real mesh3.domain=5 := by
  rw [mesh3.volume_sum]
  norm_num [mesh3,SeparatedMesh.ofTwo,Fin.sum_univ_succ,top,bottom,Cell.rational_jacobian,
    rationalJacobian,rationalEdges,topVertices,bottomVertices,Matrix.det_fin_three,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

theorem triangle_facet_null : (volume : Measure (Coordinates 2))
    (upper.map '' (bottomFace 1 '' reference 1))=0 := upper.bottom_facet_null 1

theorem tetrahedron_facet_null : (volume : Measure (Coordinates 3))
    (top.map '' (topFace 0 '' reference 2))=0 := top.top_facet_null 0

def emptyMesh : SeparatedMesh 2 0 where
  cell i := Fin.elim0 i
  separation i := Fin.elim0 i

theorem empty_mesh_volume : volume.real emptyMesh.domain=0 := by
  rw [emptyMesh.volume_sum]
  simp

theorem every_admitted_mesh_partition {n count : Nat} (m : SeparatedMesh n count)
    (f : Coordinates n → ℝ) (integrable : ∀ i,IntegrableOn f (m.cell i).domain) :
    (∫ y in m.domain,f y)=∑ i,∫ y in (m.cell i).domain,f y := m.integral_sum f integrable

#print axioms unequal_height_overlap_null
#print axioms shared_origin_upper
#print axioms shared_origin_lower
#print axioms closed_cells_are_not_disjoint
#print axioms upper_area
#print axioms lower_area
#print axioms mesh_area
#print axioms local_residual_square_integrable
#print axioms assembled_residual_squared
#print axioms assembled_residual_l2
#print axioms assembled_bound_recipe
#print axioms assembled_agrees_upper_ae
#print axioms seam_value
#print axioms polynomial_squared_moment
#print axioms assembled_polynomial_square
#print axioms assembled_polynomial_bound
#print axioms tetrahedra_overlap_null
#print axioms tetrahedra_volume
#print axioms triangle_facet_null
#print axioms tetrahedron_facet_null
#print axioms empty_mesh_volume
#print axioms every_admitted_mesh_partition
end
end GeoLean.MeshExamples
