import GeoLean.FEM.P1WeakGradient
namespace GeoLean.P1Examples
open GeoLean.FEM.SimplexIntegration MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
noncomputable section

namespace Star2
def points : Fin 4 → Fin 2 → ℚ := ![![1,1],![0,0],![3,0],![0,3]]
def connectivity : Fin 3 → Fin 3 → Fin 4 := ![![0,2,3],![0,1,3],![0,1,2]]
def vertices (i : Fin 3) (k : Fin 3) : Fin 2 → ℚ := points (connectivity i k)
def gradients : Fin 3 → Fin 2 → ℚ := ![![-1,-1],![1,0],![0,1]]
def offsets : Fin 3 → ℚ := ![3,0,0]
def conormals : Fin 3 → Fin 3 → Fin 2 → ℚ := ![![![3,3],![-2,-1],![-1,-2]],![![-3,0],![2,1],![1,-1]],![![0,-3],![1,2],![-1,1]]]
theorem nd (i : Fin 3) : (rationalEdges (vertices i)).det ≠ 0 := by revert i;decide +kernel

def separation (i j : Fin 3) (different : i≠j) : RationalSeparation (vertices i) (vertices j) where
  normal k := gradients i k-gradients j k
  nonzero := by
    have checks : ∀ i j : Fin 3,i≠j → ∃ k,gradients i k-gradients j k≠0 := by decide +kernel
    exact checks i j different
  level := offsets j-offsets i
  left_vertices k := by
    have checks : ∀ i j k : Fin 3,(∑ m,(gradients i m-gradients j m)*vertices i k m)≤offsets j-offsets i := by decide +kernel
    exact checks i j k
  right_vertices k := by
    have checks : ∀ i j k : Fin 3,offsets j-offsets i≤(∑ m,(gradients i m-gradients j m)*vertices j k m) := by decide +kernel
    exact checks i j k

def mesh : SeparatedMesh 2 3 where
  cell i := Cell.ofRationalVertices (vertices i) (nd i)
  separation i j different := (separation i j different).toReal (nd i) (nd j)

def mates : Equiv.Perm (FacetSlot 1 3) := (Equiv.swap ((0,1) : FacetSlot 1 3) (1,1)) * (Equiv.swap ((0,2) : FacetSlot 1 3) (2,1)) * (Equiv.swap ((1,2) : FacetSlot 1 3) (2,2))

theorem matched_vertices (slot : FacetSlot 1 3) (internal : mates slot≠slot) (k : Fin 2) (j : Fin 2) :
    vertices (mates slot).1 (facetVertexIndex (mates slot).2 k) j=vertices slot.1 (facetVertexIndex slot.2 k) j := by
  have checked : ∀ slot : FacetSlot 1 3,mates slot≠slot → ∀ k j,
    vertices (mates slot).1 (facetVertexIndex (mates slot).2 k) j=vertices slot.1 (facetVertexIndex slot.2 k) j := by decide +kernel
  exact checked slot internal k j

def pairing : FacetPairing mesh where
  mate := mates
  involution := by decide +kernel
  matching slot internal := {
    permutation := Equiv.refl _
    vertices := by
      intro k
      rw [Cell.facetVertex_source,Cell.facetVertex_source]
      change (Cell.ofRationalVertices (vertices (mates slot).1) (nd (mates slot).1)).vertex
        (facetVertexIndex (mates slot).2 k)=
        (Cell.ofRationalVertices (vertices slot.1) (nd slot.1)).vertex (facetVertexIndex slot.2 k)
      rw [Cell.ofRationalVertices_vertex,Cell.ofRationalVertices_vertex]
      ext j
      dsimp only [realVertices]
      exact_mod_cast matched_vertices slot internal k j }

def data : RationalP1Data mesh pairing where
  nodeCount := 4
  points := points
  cellNodes := connectivity
  nodalValues k := if k=0 then 1 else 0
  nondegenerate := nd
  cells _ := rfl
  gradient := gradients
  gradientChecks := by decide +kernel
  conormal slot := conormals slot.1 slot.2
  conormalChecks := by decide +kernel
  normalCancellation := by decide +kernel
  valueMatching := by decide +kernel
  boundaryValues := by decide +kernel

theorem source_vertex : (data.localValues 0) 0=1 := by
  have value : data.nodalValues (data.cellNodes 0 0)=(1 : ℚ) := by decide +kernel
  dsimp only [RationalP1Data.localValues]
  exact_mod_cast value
theorem nonzero_local : (mesh.cell 0).p1 (data.localValues 0) ((mesh.cell 0).vertex 0)=1 := by
  rw [Cell.p1_vertex,source_vertex]
theorem finite_norm : data.normSquared=3/4 := by decide +kernel
theorem actual_value_norm : ‖data.value‖^2=(3/4 : ℝ) := by rw [data.value_norm,finite_norm];norm_num
theorem nonzero_value : data.value≠0 := by
  intro zero
  have positive := actual_value_norm
  rw [zero] at positive
  norm_num at positive

theorem actual_weak_gradient : GeoLean.FEM.DirichletGraph.IsWeakGradient data.value data.gradientValue := data.isWeakGradient
theorem actual_h1_gradient : GeoLean.FEM.DirichletGraph.H1.gradients 1 data.h1=data.gradientValue := data.h1_gradient

theorem balance (f : Coordinates 2 → ℝ) (smooth : ContDiff ℝ 1 f) (j : Fin 2) :
    (∫ y,data.field y*coordinateDerivative f j y+data.gradientField y j*f y)=0 := data.weak_derivative smooth j

theorem retained_zero (slot : FacetSlot 1 3) (fixed : pairing.mate slot=slot) (x : Coordinates 1) :
    (mesh.cell slot.1).p1 (data.localValues slot.1) ((mesh.cell slot.1).facetMap slot.2 x)=0 := data.zero_trace slot fixed x

theorem exact_gradient (i : Fin 3) :
    (mesh.cell i).p1Derivative (data.localValues i)=covector (fun j => (gradients i j : ℝ)) := data.derivative i

#print axioms nd
#print axioms matched_vertices
#print axioms pairing
#print axioms data
#print axioms source_vertex
#print axioms nonzero_local
#print axioms finite_norm
#print axioms actual_value_norm
#print axioms nonzero_value
#print axioms actual_weak_gradient
#print axioms actual_h1_gradient
#print axioms balance
#print axioms retained_zero
#print axioms exact_gradient
end Star2

namespace Star3
def points : Fin 5 → Fin 3 → ℚ := ![![1,1,1],![0,0,0],![4,0,0],![0,4,0],![0,0,4]]
def connectivity : Fin 4 → Fin 4 → Fin 5 := ![![0,2,3,4],![0,1,3,4],![0,1,2,4],![0,1,2,3]]
def vertices (i : Fin 4) (k : Fin 4) : Fin 3 → ℚ := points (connectivity i k)
def gradients : Fin 4 → Fin 3 → ℚ := ![![-1,-1,-1],![1,0,0],![0,1,0],![0,0,1]]
def offsets : Fin 4 → ℚ := ![4,0,0,0]
def conormals : Fin 4 → Fin 4 → Fin 3 → ℚ := ![![![16,16,16],![-8,-4,-4],![-4,-8,-4],![-4,-4,-8]],![![-16,0,0],![8,4,4],![4,-4,0],![4,0,-4]],![![0,-16,0],![4,8,4],![-4,4,0],![0,4,-4]],![![0,0,-16],![4,4,8],![-4,0,4],![0,-4,4]]]
theorem nd (i : Fin 4) : (rationalEdges (vertices i)).det ≠ 0 := by revert i;decide +kernel

def separation (i j : Fin 4) (different : i≠j) : RationalSeparation (vertices i) (vertices j) where
  normal k := gradients i k-gradients j k
  nonzero := by
    have checks : ∀ i j : Fin 4,i≠j → ∃ k,gradients i k-gradients j k≠0 := by decide +kernel
    exact checks i j different
  level := offsets j-offsets i
  left_vertices k := by
    have checks : ∀ i j k : Fin 4,(∑ m,(gradients i m-gradients j m)*vertices i k m)≤offsets j-offsets i := by decide +kernel
    exact checks i j k
  right_vertices k := by
    have checks : ∀ i j k : Fin 4,offsets j-offsets i≤(∑ m,(gradients i m-gradients j m)*vertices j k m) := by decide +kernel
    exact checks i j k

def mesh : SeparatedMesh 3 4 where
  cell i := Cell.ofRationalVertices (vertices i) (nd i)
  separation i j different := (separation i j different).toReal (nd i) (nd j)

def mates : Equiv.Perm (FacetSlot 2 4) := (Equiv.swap ((0,1) : FacetSlot 2 4) (1,1)) * (Equiv.swap ((0,2) : FacetSlot 2 4) (2,1)) * (Equiv.swap ((0,3) : FacetSlot 2 4) (3,1)) * (Equiv.swap ((1,2) : FacetSlot 2 4) (2,2)) * (Equiv.swap ((1,3) : FacetSlot 2 4) (3,2)) * (Equiv.swap ((2,3) : FacetSlot 2 4) (3,3))

theorem matched_vertices (slot : FacetSlot 2 4) (internal : mates slot≠slot) (k : Fin 3) (j : Fin 3) :
    vertices (mates slot).1 (facetVertexIndex (mates slot).2 k) j=vertices slot.1 (facetVertexIndex slot.2 k) j := by
  have checked : ∀ slot : FacetSlot 2 4,mates slot≠slot → ∀ k j,
    vertices (mates slot).1 (facetVertexIndex (mates slot).2 k) j=vertices slot.1 (facetVertexIndex slot.2 k) j := by decide +kernel
  exact checked slot internal k j

def pairing : FacetPairing mesh where
  mate := mates
  involution := by decide +kernel
  matching slot internal := {
    permutation := Equiv.refl _
    vertices := by
      intro k
      rw [Cell.facetVertex_source,Cell.facetVertex_source]
      change (Cell.ofRationalVertices (vertices (mates slot).1) (nd (mates slot).1)).vertex
        (facetVertexIndex (mates slot).2 k)=
        (Cell.ofRationalVertices (vertices slot.1) (nd slot.1)).vertex (facetVertexIndex slot.2 k)
      rw [Cell.ofRationalVertices_vertex,Cell.ofRationalVertices_vertex]
      ext j
      dsimp only [realVertices]
      exact_mod_cast matched_vertices slot internal k j }

def data : RationalP1Data mesh pairing where
  nodeCount := 5
  points := points
  cellNodes := connectivity
  nodalValues k := if k=0 then 1 else 0
  nondegenerate := nd
  cells _ := rfl
  gradient := gradients
  gradientChecks := by decide +kernel
  conormal slot := conormals slot.1 slot.2
  conormalChecks := by decide +kernel
  normalCancellation := by decide +kernel
  valueMatching := by decide +kernel
  boundaryValues := by decide +kernel

theorem source_vertex : (data.localValues 0) 0=1 := by
  have value : data.nodalValues (data.cellNodes 0 0)=(1 : ℚ) := by decide +kernel
  dsimp only [RationalP1Data.localValues]
  exact_mod_cast value
theorem nonzero_local : (mesh.cell 0).p1 (data.localValues 0) ((mesh.cell 0).vertex 0)=1 := by
  rw [Cell.p1_vertex,source_vertex]
theorem finite_norm : data.normSquared=16/15 := by decide +kernel
theorem actual_value_norm : ‖data.value‖^2=(16/15 : ℝ) := by rw [data.value_norm,finite_norm];norm_num
theorem nonzero_value : data.value≠0 := by
  intro zero
  have positive := actual_value_norm
  rw [zero] at positive
  norm_num at positive

theorem actual_weak_gradient : GeoLean.FEM.DirichletGraph.IsWeakGradient data.value data.gradientValue := data.isWeakGradient
theorem actual_h1_gradient : GeoLean.FEM.DirichletGraph.H1.gradients 2 data.h1=data.gradientValue := data.h1_gradient

theorem balance (f : Coordinates 3 → ℝ) (smooth : ContDiff ℝ 1 f) (j : Fin 3) :
    (∫ y,data.field y*coordinateDerivative f j y+data.gradientField y j*f y)=0 := data.weak_derivative smooth j

theorem retained_zero (slot : FacetSlot 2 4) (fixed : pairing.mate slot=slot) (x : Coordinates 2) :
    (mesh.cell slot.1).p1 (data.localValues slot.1) ((mesh.cell slot.1).facetMap slot.2 x)=0 := data.zero_trace slot fixed x

theorem exact_gradient (i : Fin 4) :
    (mesh.cell i).p1Derivative (data.localValues i)=covector (fun j => (gradients i j : ℝ)) := data.derivative i

#print axioms nd
#print axioms matched_vertices
#print axioms pairing
#print axioms data
#print axioms source_vertex
#print axioms nonzero_local
#print axioms finite_norm
#print axioms actual_value_norm
#print axioms nonzero_value
#print axioms actual_weak_gradient
#print axioms actual_h1_gradient
#print axioms balance
#print axioms retained_zero
#print axioms exact_gradient
end Star3

end
end GeoLean.P1Examples
