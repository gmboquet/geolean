/-! Appended after the flux-assembly and H(div) fixtures. The first import is
replaced by GeoLean.FEM.MeshVariationalBridge by the test harness. -/
namespace GeoLean.FluxAssemblyExamples
open GeoLean.FEM.SimplexIntegration MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace MV
open GeoLean.FEM.MeshVariationalBridge

def slab : Slab mesh where
  lower := 0
  upper := 2
  ordered := by norm_num
  lower_vertices i k := by
    fin_cases i <;> fin_cases k <;>
      norm_num [mesh,SeparatedMesh.ofTwo,upper,lower,Cell.ofRationalVertices_vertex,
        realVertices,upperVertices,lowerVertices,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]
  upper_vertices i k := by
    fin_cases i <;> fin_cases k <;>
      norm_num [mesh,SeparatedMesh.ofTwo,upper,lower,Cell.ofRationalVertices_vertex,
        realVertices,upperVertices,lowerVertices,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

def slab3 : Slab mesh3 where
  lower := 0
  upper := 2
  ordered := by norm_num
  lower_vertices i k := by
    fin_cases i <;> fin_cases k <;>
      norm_num [mesh3,SeparatedMesh.ofTwo,top,bottom,Cell.ofRationalVertices_vertex,
        realVertices,topVertices,bottomVertices,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  upper_vertices i k := by
    fin_cases i <;> fin_cases k <;>
      norm_num [mesh3,SeparatedMesh.ofTwo,top,bottom,Cell.ofRationalVertices_vertex,
        realVertices,topVertices,bottomVertices,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

def positive2 : (0 : ℝ)<2 := by norm_num
def positive3 : (0 : ℝ)<3 := by norm_num
def certificate := equilibrated boundary constant drift source trace_checks source_checks 2 positive2
def certificate3 := equilibrated boundary3 constant3 drift3 source3 trace_checks3 source_checks3 3 positive3

theorem coercivity2 : (slab.stable 2 source positive2).alpha=2/17 := by
  norm_num [Slab.stable,GeoLean.FEM.DirichletGraph.stable,slab]

theorem coercivity3 : (slab3.stable 3 source3 positive3).alpha=3/17 := by
  norm_num [Slab.stable,GeoLean.FEM.DirichletGraph.stable,slab3]

theorem equilibrium2 (v : GeoLean.FEM.DirichletGraph.Space 1 (domain mesh)) :
    ⟪certificate.flux,(gradient mesh 2 source positive2).map v⟫_ℝ=(problem mesh 2 source).load v :=
  congrArg (fun L => L v) certificate.equation

theorem equilibrium3 (v : GeoLean.FEM.DirichletGraph.Space 2 (domain mesh3)) :
    ⟪certificate3.flux,(gradient mesh3 3 source3 positive3).map v⟫_ℝ=(problem mesh3 3 source3).load v :=
  congrArg (fun L => L v) certificate3.equation

theorem energy2 (candidate : GeoLean.FEM.DirichletGraph.Space 1 (domain mesh)) :
    ‖(gradient mesh 2 source positive2).map
      ((problem mesh 2 source).value (slab.stable 2 source positive2).defined-candidate)‖≤
      ‖certificate.flux-(gradient mesh 2 source positive2).map candidate‖ :=
  energy_majorant boundary slab constant drift source trace_checks source_checks 2 positive2 candidate

theorem energy3 (candidate : GeoLean.FEM.DirichletGraph.Space 2 (domain mesh3)) :
    ‖(gradient mesh3 3 source3 positive3).map
      ((problem mesh3 3 source3).value (slab3.stable 3 source3 positive3).defined-candidate)‖≤
      ‖certificate3.flux-(gradient mesh3 3 source3 positive3).map candidate‖ :=
  energy_majorant boundary3 slab3 constant3 drift3 source3 trace_checks3 source_checks3 3 positive3 candidate

theorem flux_norm2 : ‖certificate.flux‖^2=
    (1/2 : ℝ)*(∫ x,∑ j,(mesh.flux (rationalRT0Family constant drift) x j)^2) := by
  simpa only [one_div] using GeoLean.FEM.CartesianBridge.normalizedFlux_norm_sq 2 positive2 (flux_memLp mesh constant drift)

theorem flux_norm3 : ‖certificate3.flux‖^2=
    (1/3 : ℝ)*(∫ x,∑ j,(mesh3.flux (rationalRT0Family constant3 drift3) x j)^2) := by
  simpa only [one_div] using GeoLean.FEM.CartesianBridge.normalizedFlux_norm_sq 3 positive3 (flux_memLp mesh3 constant3 drift3)

theorem zero_trial2 :
    ‖(gradient mesh 2 source positive2).map ((problem mesh 2 source).value (slab.stable 2 source positive2).defined)‖≤
      ‖certificate.flux‖ := by simpa only [sub_zero,map_zero] using energy2 0

theorem zero_trial3 :
    ‖(gradient mesh3 3 source3 positive3).map ((problem mesh3 3 source3).value (slab3.stable 3 source3 positive3).defined)‖≤
      ‖certificate3.flux‖ := by simpa only [sub_zero,map_zero] using energy3 0

theorem finite_radius2 (radius : ℝ) (nonnegative : 0≤radius)
    (momentBound : (1/2 : ℝ)*(∫ x,∑ j,(mesh.flux (rationalRT0Family constant drift) x j)^2)≤radius^2) :
    ‖(gradient mesh 2 source positive2).map ((problem mesh 2 source).value (slab.stable 2 source positive2).defined)‖≤radius :=
  zero_trial_radius boundary slab constant drift source trace_checks source_checks 2 positive2 radius nonnegative
    (by simpa only [one_div] using momentBound)

theorem euclidean_two_components :
    ‖GeoLean.FEM.CartesianBridge.toVector 1 (![1,1] : Coordinates 2)‖^2=2 := by
  rw [GeoLean.FEM.CartesianBridge.toVector_norm_sq]
  norm_num [Fin.sum_univ_succ]

theorem source_target_definition :
    problem mesh 2 source= GeoLean.FEM.DirichletGraph.problem (domain mesh) 2 (loadValues mesh source) := rfl

theorem source_fixed : source 0= -3 ∧ source 1= -2 := by norm_num [source]

theorem slab_target_independent (other : Slab mesh) :
    (problem mesh 2 source).value (slab.stable 2 source positive2).defined=
      (problem mesh 2 source).value (other.stable 2 source positive2).defined :=
  slab.target_independent other 2 source positive2

#print axioms coercivity2
#print axioms coercivity3
#print axioms equilibrium2
#print axioms equilibrium3
#print axioms energy2
#print axioms energy3
#print axioms flux_norm2
#print axioms flux_norm3
#print axioms zero_trial2
#print axioms zero_trial3
#print axioms finite_radius2
#print axioms euclidean_two_components
#print axioms source_target_definition
#print axioms source_fixed
#print axioms slab_target_independent
end MV
end
end GeoLean.FluxAssemblyExamples
