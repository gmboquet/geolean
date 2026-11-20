import GeoLean.FEM.RT0Assembly
namespace GeoLean.FluxAssemblyExamples
open GeoLean.FEM.SimplexIntegration MeasureTheory
open scoped ContDiff
noncomputable section

def upperVertices : Fin 3 → Fin 2 → ℚ := ![![0,0],![2,0],![0,1]]
def lowerVertices : Fin 3 → Fin 2 → ℚ := ![![2,0],![0,0],![0,-3]]

theorem upper_nd : (rationalEdges upperVertices).det ≠ 0 := by
  norm_num [rationalEdges,upperVertices,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
theorem lower_nd : (rationalEdges lowerVertices).det ≠ 0 := by
  norm_num [rationalEdges,lowerVertices,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

def upper : Cell 2 := Cell.ofRationalVertices upperVertices upper_nd
def lower : Cell 2 := Cell.ofRationalVertices lowerVertices lower_nd

def separation : RationalSeparation upperVertices lowerVertices where
  normal := ![0,-1]
  nonzero := ⟨1,by norm_num⟩
  level := 0
  left_vertices j := by
    fin_cases j <;> norm_num [upperVertices,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  right_vertices j := by
    fin_cases j <;> norm_num [lowerVertices,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

def mesh : SeparatedMesh 2 2 := SeparatedMesh.ofTwo upper lower (separation.toReal upper_nd lower_nd)

def edgeMatch : FacetMatch upper 2 lower 2 where
  permutation := Equiv.swap 0 1
  vertices k := by
    rw [Cell.facetVertex_source,Cell.facetVertex_source]
    fin_cases k
    · change lower.vertex 0=upper.vertex 1
      unfold lower upper
      rw [Cell.ofRationalVertices_vertex,Cell.ofRationalVertices_vertex]
      ext j
      fin_cases j <;> norm_num [realVertices,upperVertices,lowerVertices]
    · change lower.vertex 1=upper.vertex 0
      unfold lower upper
      rw [Cell.ofRationalVertices_vertex,Cell.ofRationalVertices_vertex]
      ext j
      fin_cases j <;> norm_num [realVertices,upperVertices,lowerVertices]

def pairing : FacetPairing mesh := FacetPairing.single mesh (0,2) (1,2) (by decide +kernel) edgeMatch

def constant : Fin 2 → Fin 2 → ℚ := fun i => if i=0 then ![1,2] else ![2,-2]
def drift : Fin 2 → ℚ := ![3,6]
def source : Fin 2 → ℚ := ![-3,-2]

theorem trace_checks (slot : FacetSlot 1 2) (internal : pairing.mate slot ≠ slot) :
    rationalRT0Trace (constant slot.1) (drift slot.1) slot.2+
      rationalRT0Trace (constant (pairing.mate slot).1) (drift (pairing.mate slot).1) (pairing.mate slot).2=0 := by
  revert slot
  decide +kernel

theorem source_checks (i : Fin 2) : (mesh.cell i).jacobian*(source i : ℝ)+(2 : ℝ)*(drift i : ℝ)=0 := by
  fin_cases i <;> norm_num [mesh,SeparatedMesh.ofTwo,upper,lower,Cell.rational_jacobian,
    rationalJacobian,rationalEdges,upperVertices,lowerVertices,source,drift,Matrix.det_fin_two,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem reversed_edge_map (x : Coordinates 1) :
    lower.facetMap 2 (permuteSimplex (Equiv.swap 0 1) x)=upper.facetMap 2 x := edgeMatch.map_eq x

theorem edge_parameter_reflection (x : Coordinates 1) :
    permuteSimplex (Equiv.swap 0 1) x 0=1-x 0 := by
  change height x=1-x 0
  simp [height]

theorem edge_integral_cancel {f : Coordinates 2 → ℝ} (scalar : Continuous f) :
    upper.facetIntegral (rationalRT0Family constant drift 0) 2 f+
      lower.facetIntegral (rationalRT0Family constant drift 1) 2 f=0 := by
  apply edgeMatch.cancel_continuous (rt0Flux_c1 _ _).continuous (rt0Flux_c1 _ _).continuous scalar
  intro x
  change upper.facetFlux (rt0Flux _ _) 2 x+lower.facetFlux (rt0Flux _ _) 2 _=0
  rw [Cell.rt0_facetFlux,Cell.rt0_facetFlux]
  rw [rationalRT0Trace_cast,rationalRT0Trace_cast]
  exact_mod_cast (by decide +kernel : rationalRT0Trace (constant 0) (drift 0) 2+
    rationalRT0Trace (constant 1) (drift 1) 2=0)

theorem triangle_global_green {f : Coordinates 2 → ℝ} (scalar : ContDiff ℝ 1 f) :
    (∫ y in mesh.domain,fderiv ℝ f y (mesh.flux (rationalRT0Family constant drift) y)+
      mesh.fluxDivergence (rationalRT0Family constant drift) y*f y)=
      pairing.boundarySum (rationalRT0Family constant drift) f :=
  pairing.rational_rt0_green constant drift scalar trace_checks

theorem triangle_divergence_source : mesh.fluxDivergence (rationalRT0Family constant drift)=
    (fun y => -mesh.field (fun i _ => (source i : ℝ)) y) :=
  mesh.rational_rt0_divergence_source constant drift source source_checks

theorem triangle_weak_equilibrium {f : Coordinates 2 → ℝ} (scalar : ContDiff ℝ 1 f)
    (boundary : ∀ slot,pairing.mate slot=slot → ∀ x ∈ reference 1,f ((mesh.cell slot.1).facetMap slot.2 x)=0) :
    (∫ y in mesh.domain,fderiv ℝ f y (mesh.flux (rationalRT0Family constant drift) y)-
      mesh.field (fun i _ => (source i : ℝ)) y*f y)=0 :=
  pairing.rational_rt0_equilibrium constant drift source scalar trace_checks source_checks boundary

theorem facet_count : Fintype.card (FacetSlot 1 2)=6 := by decide +kernel

theorem outer_facet_retained : pairing.mate ((0,0) : FacetSlot 1 2)=(0,0) := by decide +kernel

theorem boundary_constant_one : pairing.boundarySum (rationalRT0Family constant drift) (fun _ => 1)=9 := by
  unfold FacetPairing.boundarySum SeparatedMesh.facetContribution
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ]
  have traceIntegral (cell : Cell 2) (i : Fin 2) (face : Fin 3) :
      cell.facetIntegral (rationalRT0Family constant drift i) face (fun _ => 1)=
        rt0Trace (fun j => (constant i j : ℝ)) (drift i : ℝ) face := by
    exact (cell.rt0_facetIntegral_constant _ _ face 1).trans (by simp)
  simp_rw [traceIntegral,rationalRT0Trace_cast]
  norm_num [pairing,FacetPairing.single,Equiv.swap_apply_def,Fin.ext_iff]
  change ((rationalRT0Trace (constant 0) (drift 0) 0 : ℚ) : ℝ)+
    ((rationalRT0Trace (constant 0) (drift 0) 1 : ℚ) : ℝ)+
    (((rationalRT0Trace (constant 1) (drift 1) 0 : ℚ) : ℝ)+
      ((rationalRT0Trace (constant 1) (drift 1) 1 : ℚ) : ℝ))=9
  exact_mod_cast (by decide +kernel : rationalRT0Trace (constant 0) (drift 0) 0+
    rationalRT0Trace (constant 0) (drift 0) 1+
    (rationalRT0Trace (constant 1) (drift 1) 0+rationalRT0Trace (constant 1) (drift 1) 1)=9)

theorem upper_jacobian : upper.jacobian=2 := by
  unfold upper
  rw [Cell.rational_jacobian]
  norm_num [rationalJacobian,rationalEdges,upperVertices,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

theorem lower_first_vertex : lower.facetVertex 2 0 0=2 := by
  rw [Cell.facetVertex_source]
  change lower.vertex 0 0=2
  unfold lower
  rw [Cell.ofRationalVertices_vertex]
  norm_num [realVertices,lowerVertices]

def scalarTest (y : Coordinates 2) : ℝ := y 0*(2-y 0-2*y 1)*(6-3*y 0+2*y 1)

theorem scalarTest_c1 : ContDiff ℝ 1 scalarTest := by unfold scalarTest;fun_prop

theorem scalarTest_nonzero : scalarTest ![1,0]=3 := by norm_num [scalarTest]

theorem scalarTest_boundary (slot : FacetSlot 1 2) (fixed : pairing.mate slot=slot)
    (x : Coordinates 1) (_inside : x ∈ reference 1) : scalarTest ((mesh.cell slot.1).facetMap slot.2 x)=0 := by
  rcases slot with ⟨i,face⟩
  fin_cases i <;> fin_cases face
  · change scalarTest (upper.map (topFace 0 x))=0
    norm_num [scalarTest,Cell.map_apply,upper,Cell.ofRationalVertices,Cell.ofVertices,edgeFromVertices,
      realVertices,upperVertices,topFace,Fin.insertNth_zero',height,Fin.sum_univ_succ,
      Matrix.mulVec,dotProduct,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]; ring_nf; simp
  · change scalarTest (upper.map (bottomFace 0 x))=0
    norm_num [scalarTest,Cell.map_apply,upper,Cell.ofRationalVertices,Cell.ofVertices,edgeFromVertices,
      realVertices,upperVertices,bottomFace,Fin.insertNth_zero',height,Fin.sum_univ_succ,
      Matrix.mulVec,dotProduct,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  · exact (by decide +kernel : pairing.mate ((0,2) : FacetSlot 1 2) ≠ (0,2)) fixed |>.elim
  · change scalarTest (lower.map (topFace 0 x))=0
    norm_num [scalarTest,Cell.map_apply,lower,Cell.ofRationalVertices,Cell.ofVertices,edgeFromVertices,
      realVertices,lowerVertices,topFace,Fin.insertNth_zero',height,Fin.sum_univ_succ,
      Matrix.mulVec,dotProduct,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]; ring_nf; simp
  · change scalarTest (lower.map (bottomFace 0 x))=0
    norm_num [scalarTest,Cell.map_apply,lower,Cell.ofRationalVertices,Cell.ofVertices,edgeFromVertices,
      realVertices,lowerVertices,bottomFace,Fin.insertNth_zero',height,Fin.sum_univ_succ,
      Matrix.mulVec,dotProduct,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]; ring_nf; simp
  · exact (by decide +kernel : pairing.mate ((1,2) : FacetSlot 1 2) ≠ (1,2)) fixed |>.elim

theorem nonzero_test_equilibrium :
    (∫ y in mesh.domain,fderiv ℝ scalarTest y (mesh.flux (rationalRT0Family constant drift) y)-
      mesh.field (fun i _ => (source i : ℝ)) y*scalarTest y)=0 :=
  triangle_weak_equilibrium scalarTest_c1 scalarTest_boundary

def topVertices : Fin 4 → Fin 3 → ℚ := ![![0,0,0],![2,0,0],![0,3,0],![0,0,1]]
def bottomVertices : Fin 4 → Fin 3 → ℚ := ![![2,0,0],![0,0,0],![0,3,0],![0,0,-4]]

theorem top_nd : (rationalEdges topVertices).det ≠ 0 := by
  norm_num [rationalEdges,topVertices,Matrix.det_fin_three,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
theorem bottom_nd : (rationalEdges bottomVertices).det ≠ 0 := by
  norm_num [rationalEdges,bottomVertices,Matrix.det_fin_three,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

def top : Cell 3 := Cell.ofRationalVertices topVertices top_nd
def bottom : Cell 3 := Cell.ofRationalVertices bottomVertices bottom_nd

def separation3 : RationalSeparation topVertices bottomVertices where
  normal := ![0,0,-1]
  nonzero := ⟨2,by norm_num [Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]⟩
  level := 0
  left_vertices j := by
    fin_cases j <;> norm_num [topVertices,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  right_vertices j := by
    fin_cases j <;> norm_num [bottomVertices,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

def mesh3 : SeparatedMesh 3 2 := SeparatedMesh.ofTwo top bottom (separation3.toReal top_nd bottom_nd)

def faceMatch3 : FacetMatch top 3 bottom 3 where
  permutation := Equiv.swap 0 1
  vertices k := by
    rw [Cell.facetVertex_source,Cell.facetVertex_source]
    fin_cases k
    · change bottom.vertex 0=top.vertex 1
      unfold bottom top
      rw [Cell.ofRationalVertices_vertex,Cell.ofRationalVertices_vertex]
      ext j
      fin_cases j <;> norm_num [realVertices,topVertices,bottomVertices,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · change bottom.vertex 1=top.vertex 0
      unfold bottom top
      rw [Cell.ofRationalVertices_vertex,Cell.ofRationalVertices_vertex]
      ext j
      fin_cases j <;> norm_num [realVertices,topVertices,bottomVertices,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
    · change bottom.vertex 2=top.vertex 2
      unfold bottom top
      rw [Cell.ofRationalVertices_vertex,Cell.ofRationalVertices_vertex]
      ext j
      fin_cases j <;> norm_num [realVertices,topVertices,bottomVertices,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

def pairing3 : FacetPairing mesh3 := FacetPairing.single mesh3 (0,3) (1,3) (by decide +kernel) faceMatch3
def constant3 : Fin 2 → Fin 3 → ℚ := fun i => if i=0 then ![1,2,3] else ![4,5,-3]
def drift3 : Fin 2 → ℚ := ![2,8]
def source3 : Fin 2 → ℚ := fun _ => -1

theorem trace_checks3 (slot : FacetSlot 2 2) (internal : pairing3.mate slot ≠ slot) :
    rationalRT0Trace (constant3 slot.1) (drift3 slot.1) slot.2+
      rationalRT0Trace (constant3 (pairing3.mate slot).1) (drift3 (pairing3.mate slot).1) (pairing3.mate slot).2=0 := by
  revert slot
  decide +kernel

theorem source_checks3 (i : Fin 2) : (mesh3.cell i).jacobian*(source3 i : ℝ)+(3 : ℝ)*(drift3 i : ℝ)=0 := by
  fin_cases i <;> norm_num [mesh3,SeparatedMesh.ofTwo,top,bottom,Cell.rational_jacobian,
    rationalJacobian,rationalEdges,topVertices,bottomVertices,source3,drift3,Matrix.det_fin_three,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

theorem reversed_face_map (x : Coordinates 2) :
    bottom.facetMap 3 (permuteSimplex (Equiv.swap 0 1) x)=top.facetMap 3 x := faceMatch3.map_eq x

theorem tetrahedra_global_green {f : Coordinates 3 → ℝ} (scalar : ContDiff ℝ 1 f) :
    (∫ y in mesh3.domain,fderiv ℝ f y (mesh3.flux (rationalRT0Family constant3 drift3) y)+
      mesh3.fluxDivergence (rationalRT0Family constant3 drift3) y*f y)=
      pairing3.boundarySum (rationalRT0Family constant3 drift3) f :=
  pairing3.rational_rt0_green constant3 drift3 scalar trace_checks3

theorem tetrahedra_weak_equilibrium {f : Coordinates 3 → ℝ} (scalar : ContDiff ℝ 1 f)
    (boundary : ∀ slot,pairing3.mate slot=slot → ∀ x ∈ reference 2,f ((mesh3.cell slot.1).facetMap slot.2 x)=0) :
    (∫ y in mesh3.domain,fderiv ℝ f y (mesh3.flux (rationalRT0Family constant3 drift3) y)-
      mesh3.field (fun i _ => (source3 i : ℝ)) y*f y)=0 :=
  pairing3.rational_rt0_equilibrium constant3 drift3 source3 scalar trace_checks3 source_checks3 boundary

theorem permuted_triangle_jacobian : (permutationCell (Equiv.swap (0 : Fin 3) 1)).jacobian=1 :=
  permutationCell_jacobian _

theorem every_face_relabeling (permutation : Equiv.Perm (Fin 3)) (f : Coordinates 2 → ℝ) :
    (∫ x in reference 2,f (permuteSimplex permutation x))=∫ x in reference 2,f x := integral_permuteSimplex _ _

#print axioms trace_checks
#print axioms source_checks
#print axioms reversed_edge_map
#print axioms edge_parameter_reflection
#print axioms edge_integral_cancel
#print axioms triangle_global_green
#print axioms triangle_divergence_source
#print axioms triangle_weak_equilibrium
#print axioms facet_count
#print axioms outer_facet_retained
#print axioms boundary_constant_one
#print axioms upper_jacobian
#print axioms lower_first_vertex
#print axioms scalarTest_c1
#print axioms scalarTest_nonzero
#print axioms scalarTest_boundary
#print axioms nonzero_test_equilibrium
#print axioms trace_checks3
#print axioms source_checks3
#print axioms reversed_face_map
#print axioms tetrahedra_global_green
#print axioms tetrahedra_weak_equilibrium
#print axioms permuted_triangle_jacobian
#print axioms every_face_relabeling
end
end GeoLean.FluxAssemblyExamples
