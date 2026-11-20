import GeoLean.FEM.BoundaryCompletion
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

namespace Completion
open GeoLean.FEM.MeshVariationalBridge

theorem finite_envelopes : data.valueEnvelope=3 ∧ ∀ j,data.gradientEnvelope j=2 := by decide +kernel

theorem actual_dirichlet_value :
    GeoLean.FEM.DirichletGraph.values (domain mesh) data.dirichlet=data.value := data.dirichlet_value

theorem actual_dirichlet_gradient :
    GeoLean.FEM.DirichletGraph.gradients (domain mesh) data.dirichlet=data.gradientValue := data.dirichlet_gradient

theorem nonzero_dirichlet : GeoLean.FEM.DirichletGraph.values (domain mesh) data.dirichlet≠0 := by
  rw [actual_dirichlet_value]
  exact nonzero_value

def boundaryRat (slot : FacetSlot 1 3) (fixed : pairing.mate slot=slot)
    (j : Fin 3) (different : j≠slot.1) :
    RationalFacetExclusion (vertices slot.1) (vertices j) slot.2 where
  separation := separation slot.1 j (Ne.symm different)
  strict_vertex := by
    have checked : ∀ slot : FacetSlot 1 3,mates slot=slot → ∀ j : Fin 3,j≠slot.1 →
        ∃ k,(∑ m,(gradients slot.1 m-gradients j m)*vertices slot.1 (facetVertexIndex slot.2 k) m)<offsets j-offsets slot.1 := by
      decide +kernel
    exact checked slot fixed j different

def boundary : MeshBoundary pairing where
  exclusion slot fixed j different := (boundaryRat slot fixed j different).toReal (nd slot.1) (nd j)

def slab : Slab mesh where
  lower := 0
  upper := 3
  ordered := by norm_num
  lower_vertices i k := by
    norm_num only [Rat.cast_zero]
    change (0 : ℝ)≤(Cell.ofRationalVertices (vertices i) (nd i)).vertex k 0
    rw [Cell.ofRationalVertices_vertex]
    dsimp only [realVertices]
    have checked : ∀ i k,(0 : ℚ)≤vertices i k 0 := by decide +kernel
    exact_mod_cast checked i k
  upper_vertices i k := by
    change (Cell.ofRationalVertices (vertices i) (nd i)).vertex k 0≤(3 : ℝ)
    rw [Cell.ofRationalVertices_vertex]
    dsimp only [realVertices]
    have checked : ∀ i k,vertices i k 0≤(3 : ℚ) := by decide +kernel
    exact_mod_cast checked i k

def loads : Fin 3 → ℚ := fun _ => 1
def fluxConstant : Fin 3 → Fin 2 → ℚ := ![![-3/2,-3/2],![3/2,0],![3/2,0]]
def fluxDrift : Fin 3 → ℚ := fun _ => -3/2

theorem trace_checks : ∀ slot : FacetSlot 1 3,pairing.mate slot≠slot →
    rationalRT0Trace (fluxConstant slot.1) (fluxDrift slot.1) slot.2+
      rationalRT0Trace (fluxConstant (pairing.mate slot).1) (fluxDrift (pairing.mate slot).1) (pairing.mate slot).2=0 := by
  decide +kernel

theorem source_checks (i : Fin 3) :
    (mesh.cell i).jacobian*(loads i : ℝ)+(2 : ℝ)*(fluxDrift i : ℝ)=0 := by
  change (Cell.ofRationalVertices (vertices i) (nd i)).jacobian*(loads i : ℝ)+(2 : ℝ)*(fluxDrift i : ℝ)=0
  rw [Cell.rational_jacobian]
  have checked : ∀ i,rationalJacobian (vertices i)*loads i+(2 : ℚ)*fluxDrift i=0 := by decide +kernel
  exact_mod_cast checked i

def flux : RationalRT0Certificate mesh pairing loads where
  vertices := vertices
  nondegenerate := nd
  cells _ := rfl
  constant := fluxConstant
  drift := fluxDrift
  traceChecks := trace_checks
  sourceChecks := source_checks

theorem finite_residual : flux.residualSquared 1 data.gradient=51/8 := by decide +kernel

theorem positive : (0 : ℝ)<((1 : ℚ) : ℝ) := by norm_num
theorem positiveQ : (0 : ℚ)<1 := by norm_num

/-- A closed error bound for the actual nonzero source-defined P1 trial and
the fixed load-one diffusion target. No exact solution or membership witness
is submitted. -/
theorem numeric_energy_error :
    ‖(gradient mesh ((1 : ℚ) : ℝ) loads positive).map
      ((problem mesh ((1 : ℚ) : ℝ) loads).value (slab.stable ((1 : ℚ) : ℝ) loads positive).defined-data.dirichlet)‖≤((3 : ℚ) : ℝ) := by
  exact data.automatic_energy_radius flux boundary slab 1 positiveQ 3 (by norm_num) (by decide +kernel)

theorem actual_value_bound :
    ∀ᵐ x ∂GeoLean.FEM.DirichletGraph.measure 1,‖data.value x‖≤3 := by
  have bound := data.value_bound
  rw [finite_envelopes.1] at bound
  exact bound

#print axioms GeoLean.P1Examples.Star2.Completion.finite_envelopes
#print axioms GeoLean.P1Examples.Star2.Completion.actual_dirichlet_value
#print axioms GeoLean.P1Examples.Star2.Completion.actual_dirichlet_gradient
#print axioms GeoLean.P1Examples.Star2.Completion.nonzero_dirichlet
#print axioms GeoLean.P1Examples.Star2.Completion.boundary
#print axioms GeoLean.P1Examples.Star2.Completion.trace_checks
#print axioms GeoLean.P1Examples.Star2.Completion.source_checks
#print axioms GeoLean.P1Examples.Star2.Completion.finite_residual
#print axioms GeoLean.P1Examples.Star2.Completion.numeric_energy_error
#print axioms GeoLean.P1Examples.Star2.Completion.actual_value_bound
end Completion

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

namespace Completion
open GeoLean.FEM.MeshVariationalBridge

theorem finite_envelopes : data.valueEnvelope=4 ∧ ∀ j,data.gradientEnvelope j=2 := by decide +kernel

theorem actual_dirichlet_value :
    GeoLean.FEM.DirichletGraph.values (domain mesh) data.dirichlet=data.value := data.dirichlet_value

theorem actual_dirichlet_gradient :
    GeoLean.FEM.DirichletGraph.gradients (domain mesh) data.dirichlet=data.gradientValue := data.dirichlet_gradient

theorem nonzero_dirichlet : GeoLean.FEM.DirichletGraph.values (domain mesh) data.dirichlet≠0 := by
  rw [actual_dirichlet_value]
  exact nonzero_value

def boundaryRat (slot : FacetSlot 2 4) (fixed : pairing.mate slot=slot)
    (j : Fin 4) (different : j≠slot.1) :
    RationalFacetExclusion (vertices slot.1) (vertices j) slot.2 where
  separation := separation slot.1 j (Ne.symm different)
  strict_vertex := by
    have checked : ∀ slot : FacetSlot 2 4,mates slot=slot → ∀ j : Fin 4,j≠slot.1 →
        ∃ k,(∑ m,(gradients slot.1 m-gradients j m)*vertices slot.1 (facetVertexIndex slot.2 k) m)<offsets j-offsets slot.1 := by
      decide +kernel
    exact checked slot fixed j different

def boundary : MeshBoundary pairing where
  exclusion slot fixed j different := (boundaryRat slot fixed j different).toReal (nd slot.1) (nd j)

def slab : Slab mesh where
  lower := 0
  upper := 4
  ordered := by norm_num
  lower_vertices i k := by
    norm_num only [Rat.cast_zero]
    change (0 : ℝ)≤(Cell.ofRationalVertices (vertices i) (nd i)).vertex k 0
    rw [Cell.ofRationalVertices_vertex]
    dsimp only [realVertices]
    have checked : ∀ i k,(0 : ℚ)≤vertices i k 0 := by decide +kernel
    exact_mod_cast checked i k
  upper_vertices i k := by
    change (Cell.ofRationalVertices (vertices i) (nd i)).vertex k 0≤(4 : ℝ)
    rw [Cell.ofRationalVertices_vertex]
    dsimp only [realVertices]
    have checked : ∀ i k,vertices i k 0≤(4 : ℚ) := by decide +kernel
    exact_mod_cast checked i k

def loads : Fin 4 → ℚ := fun _ => 1
def fluxConstant : Fin 4 → Fin 3 → ℚ := ![![-16/3,-16/3,-16/3],![16/3,0,0],![16/3,0,0],![16/3,0,0]]
def fluxDrift : Fin 4 → ℚ := fun _ => -16/3

theorem trace_checks : ∀ slot : FacetSlot 2 4,pairing.mate slot≠slot →
    rationalRT0Trace (fluxConstant slot.1) (fluxDrift slot.1) slot.2+
      rationalRT0Trace (fluxConstant (pairing.mate slot).1) (fluxDrift (pairing.mate slot).1) (pairing.mate slot).2=0 := by
  decide +kernel

theorem source_checks (i : Fin 4) :
    (mesh.cell i).jacobian*(loads i : ℝ)+(3 : ℝ)*(fluxDrift i : ℝ)=0 := by
  change (Cell.ofRationalVertices (vertices i) (nd i)).jacobian*(loads i : ℝ)+(3 : ℝ)*(fluxDrift i : ℝ)=0
  rw [Cell.rational_jacobian]
  have checked : ∀ i,rationalJacobian (vertices i)*loads i+(3 : ℚ)*fluxDrift i=0 := by decide +kernel
  exact_mod_cast checked i

def flux : RationalRT0Certificate mesh pairing loads where
  vertices := vertices
  nondegenerate := nd
  cells _ := rfl
  constant := fluxConstant
  drift := fluxDrift
  traceChecks := trace_checks
  sourceChecks := source_checks

theorem finite_residual : flux.residualSquared 1 data.gradient=736/45 := by decide +kernel

theorem positive : (0 : ℝ)<((1 : ℚ) : ℝ) := by norm_num
theorem positiveQ : (0 : ℚ)<1 := by norm_num

/-- A closed error bound for the actual nonzero source-defined P1 trial and
the fixed load-one diffusion target. No exact solution or membership witness
is submitted. -/
theorem numeric_energy_error :
    ‖(gradient mesh ((1 : ℚ) : ℝ) loads positive).map
      ((problem mesh ((1 : ℚ) : ℝ) loads).value (slab.stable ((1 : ℚ) : ℝ) loads positive).defined-data.dirichlet)‖≤((5 : ℚ) : ℝ) := by
  exact data.automatic_energy_radius flux boundary slab 1 positiveQ 5 (by norm_num) (by decide +kernel)

theorem actual_value_bound :
    ∀ᵐ x ∂GeoLean.FEM.DirichletGraph.measure 2,‖data.value x‖≤4 := by
  have bound := data.value_bound
  rw [finite_envelopes.1] at bound
  exact bound

#print axioms GeoLean.P1Examples.Star3.Completion.finite_envelopes
#print axioms GeoLean.P1Examples.Star3.Completion.actual_dirichlet_value
#print axioms GeoLean.P1Examples.Star3.Completion.actual_dirichlet_gradient
#print axioms GeoLean.P1Examples.Star3.Completion.nonzero_dirichlet
#print axioms GeoLean.P1Examples.Star3.Completion.boundary
#print axioms GeoLean.P1Examples.Star3.Completion.trace_checks
#print axioms GeoLean.P1Examples.Star3.Completion.source_checks
#print axioms GeoLean.P1Examples.Star3.Completion.finite_residual
#print axioms GeoLean.P1Examples.Star3.Completion.numeric_energy_error
#print axioms GeoLean.P1Examples.Star3.Completion.actual_value_bound
end Completion

end Star3

end
end GeoLean.P1Examples
