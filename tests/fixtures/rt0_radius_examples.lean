/-! Appended to the existing mesh variational fixture cohort, imported through
GeoLean.FEM.MeshEnergyRadius. All norm/radius arithmetic is kernel reduction. -/
namespace GeoLean.FluxAssemblyExamples
open GeoLean.FEM.SimplexIntegration GeoLean.FEM.MeshVariationalBridge MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Radius

def data2 : RationalRT0Certificate mesh pairing source where
  vertices := ![upperVertices,lowerVertices]
  nondegenerate i := by fin_cases i;exact upper_nd;exact lower_nd
  cells i := by fin_cases i <;> rfl
  constant := constant
  drift := drift
  traceChecks := trace_checks
  sourceChecks := source_checks

def data3 : RationalRT0Certificate mesh3 pairing3 source3 where
  vertices := ![topVertices,bottomVertices]
  nondegenerate i := by fin_cases i;exact top_nd;exact bottom_nd
  cells i := by fin_cases i <;> rfl
  constant := constant3
  drift := drift3
  traceChecks := trace_checks3
  sourceChecks := source_checks3

theorem upper_moment : rt0CellNormSquared upperVertices (constant 0) (drift 0)=55/8 := by decide +kernel
theorem lower_moment : rt0CellNormSquared lowerVertices (constant 1) (drift 1)=15/2 := by decide +kernel
theorem top_moment : rt0CellNormSquared topVertices (constant3 0) (drift3 0)=199/90 := by decide +kernel
theorem bottom_moment : rt0CellNormSquared bottomVertices (constant3 1) (drift3 1)=5513/720 := by decide +kernel
theorem exact_norm2 : data2.normSquared=115/8 := by decide +kernel
theorem exact_norm3 : data3.normSquared=1421/144 := by decide +kernel

theorem actual_integral2 :
    (∫ y,∑ j,mesh.flux (rationalRT0Family constant drift) y j^2)=(115/8 : ℝ) := by
  have equality := data2.norm_integral
  rw [exact_norm2] at equality
  norm_num at equality
  exact equality

theorem actual_integral3 :
    (∫ y,∑ j,mesh3.flux (rationalRT0Family constant3 drift3) y j^2)=(1421/144 : ℝ) := by
  have equality := data3.norm_integral
  rw [exact_norm3] at equality
  norm_num at equality
  exact equality

theorem normalized_norm2 : ‖MV.certificate.flux‖^2=(115/16 : ℝ) := by
  have exactNorm := data2.normalized_norm 2 (by norm_num)
  rw [exact_norm2] at exactNorm
  norm_num at exactNorm
  exact exactNorm

theorem normalized_norm3 : ‖MV.certificate3.flux‖^2=(1421/432 : ℝ) := by
  have exactNorm := data3.normalized_norm 3 (by norm_num)
  rw [exact_norm3] at exactNorm
  norm_num at exactNorm
  exact exactNorm

/-- Closed numerical bounds on the actual unknown solutions: no exact solution,
norm-integral premise or floating evaluation is supplied. -/
theorem numeric_energy2 :
    ‖(gradient mesh 2 source MV.positive2).map
      ((problem mesh 2 source).value (MV.slab.stable 2 source MV.positive2).defined)‖≤3 := by
  exact data2.zero_energy_radius boundary MV.slab 2 (by norm_num) 3 (by norm_num) (by decide +kernel)

theorem numeric_energy3 :
    ‖(gradient mesh3 3 source3 MV.positive3).map
      ((problem mesh3 3 source3).value (MV.slab3.stable 3 source3 MV.positive3).defined)‖≤2 := by
  exact data3.zero_energy_radius boundary3 MV.slab3 3 (by norm_num) 2 (by norm_num) (by decide +kernel)

def gradient2 : Fin 2 → Fin 2 → ℚ := fun _ => ![1,2]
def gradient3 : Fin 2 → Fin 3 → ℚ := fun _ => ![1,2,3]

theorem exact_residual2 : data2.residualSquared 2 gradient2=723/8 := by decide +kernel
theorem exact_residual3 : data3.residualSquared 3 gradient3=83717/144 := by decide +kernel

theorem actual_residual2 :
    (∫ y,∑ j,(mesh.rt0Residual constant drift 2 gradient2 y j)^2)=(723/8 : ℝ) := by
  have equality := data2.residual_integral 2 gradient2
  rw [exact_residual2] at equality
  norm_num at equality
  exact equality

theorem actual_residual3 :
    (∫ y,∑ j,(mesh3.rt0Residual constant3 drift3 3 gradient3 y j)^2)=(83717/144 : ℝ) := by
  have equality := data3.residual_integral 3 gradient3
  rw [exact_residual3] at equality
  norm_num at equality
  exact equality

theorem gradient2_norm :
    ‖GeoLean.FEM.CartesianBridge.flux (mesh.constantGradient_memLp gradient2)‖^2=(20 : ℝ) := by
  rw [GeoLean.FEM.CartesianBridge.flux_norm_sq]
  change (∫ y,∑ j,mesh.field (fun i _ j => (gradient2 i j : ℝ)) y j^2)=20
  rw [mesh.field_norm_integral _ (fun _ => continuous_const)]
  simp only [gradient2,Fin.sum_univ_succ]
  norm_num [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,Cell.volume,mesh,SeparatedMesh.ofTwo,
    upper,lower,Cell.rational_jacobian,rationalJacobian,rationalEdges,upperVertices,lowerVertices,
    Matrix.det_fin_two,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

/-- These gradient arrays are not asserted to come from a homogeneous trial.
The actual graph membership and weak-gradient equality remain explicit. -/
theorem conditional_trial2 (candidate : GeoLean.FEM.DirichletGraph.Space 1 (domain mesh))
    (agrees : GeoLean.FEM.DirichletGraph.gradients (domain mesh) candidate=
      GeoLean.FEM.CartesianBridge.flux (mesh.constantGradient_memLp gradient2)) :
    ‖(gradient mesh 2 source MV.positive2).map
      ((problem mesh 2 source).value (MV.slab.stable 2 source MV.positive2).defined-candidate)‖≤7 := by
  exact data2.energy_radius boundary MV.slab 2 (by norm_num) candidate gradient2 agrees
    7 (by norm_num) (by decide +kernel)

theorem conditional_trial3 (candidate : GeoLean.FEM.DirichletGraph.Space 2 (domain mesh3))
    (agrees : GeoLean.FEM.DirichletGraph.gradients (domain mesh3) candidate=
      GeoLean.FEM.CartesianBridge.flux (mesh3.constantGradient_memLp gradient3)) :
    ‖(gradient mesh3 3 source3 MV.positive3).map
      ((problem mesh3 3 source3).value (MV.slab3.stable 3 source3 MV.positive3).defined-candidate)‖≤14 := by
  exact data3.energy_radius boundary3 MV.slab3 3 (by norm_num) candidate gradient3 agrees
    14 (by norm_num) (by decide +kernel)

def reflected : Fin 3 → Fin 2 → ℚ := ![![0,0],![0,1],![2,0]]
theorem reflected_norm : rt0CellNormSquared reflected ![2,1] 3=55/8 := by decide +kernel
theorem reflected_jacobian : rationalJacobian reflected=2 := by decide +kernel

#print axioms data2
#print axioms data3
#print axioms upper_moment
#print axioms lower_moment
#print axioms top_moment
#print axioms bottom_moment
#print axioms exact_norm2
#print axioms exact_norm3
#print axioms actual_integral2
#print axioms actual_integral3
#print axioms normalized_norm2
#print axioms normalized_norm3
#print axioms numeric_energy2
#print axioms numeric_energy3
#print axioms exact_residual2
#print axioms exact_residual3
#print axioms actual_residual2
#print axioms actual_residual3
#print axioms gradient2_norm
#print axioms conditional_trial2
#print axioms conditional_trial3
#print axioms reflected_norm
#print axioms reflected_jacobian
end Radius
end
end GeoLean.FluxAssemblyExamples
