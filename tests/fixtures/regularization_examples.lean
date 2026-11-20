import GeoLean.FEM.GraphRegularization

namespace GeoLean.RegularizationExamples
open GeoLean.FEM.DirichletGraph
open GeoLean.FEM.DirichletGraph.Regularization
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Convolution Topology
noncomputable section

theorem global_bound {d : Nat} (f : Point d → ℝ) (continuous : Continuous f)
    (compact : HasCompactSupport f) : ∃ M : ℝ,0≤M ∧ ∀ x,‖f x‖≤M := by
  obtain ⟨C,bounded⟩ := compact.exists_bound_of_continuousOn continuous.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x
  by_cases inside : x∈tsupport f
  · exact (bounded x inside).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport inside,norm_zero]
    exact le_max_left _ _

theorem source_support {d : Nat} (t : Test d) :
    ∀ᵐ x ∂GeoLean.FEM.DirichletGraph.measure d,x∉tsupport t.function → t.value x=0 := by
  filter_upwards [t.value_ae] with x same outside
  rw [same,image_eq_zero_of_notMem_tsupport outside]

theorem derivative_support {d : Nat} (t : Test d) :
    ∀ᵐ x ∂GeoLean.FEM.DirichletGraph.measure d,x∉tsupport t.function → t.gradientValue x=0 := by
  filter_upwards [t.gradientValue_ae] with x same outside
  rw [same]
  ext i
  simp [smoothGradient,fderiv_of_notMem_tsupport ℝ outside]

theorem envelopes {d : Nat} (t : Test d) :
    ∃ M : ℝ,∃ G : Fin (d+1) → ℝ,0≤M ∧ (∀ i,0≤G i) ∧
      (∀ᵐ x ∂GeoLean.FEM.DirichletGraph.measure d,‖t.value x‖≤M) ∧ (∀ i,∀ᵐ x ∂GeoLean.FEM.DirichletGraph.measure d,‖t.gradientValue x i‖≤G i) := by
  obtain ⟨M,positive,bounded⟩ := global_bound t.function t.smooth.continuous t.compact
  have components (i : Fin (d+1)) := global_bound (fun x => t.partial i x)
    ((coordinate d i).continuous.comp (smoothGradient_continuous t.smooth))
    ((smoothGradient_compact t.compact).comp_left (coordinate d i).map_zero)
  choose G gPositive gBounded using components
  refine ⟨M,G,positive,gPositive,?_,?_⟩
  · filter_upwards [t.value_ae] with x same
    rw [same]
    exact bounded x
  · intro i
    filter_upwards [t.gradientValue_ae] with x same
    rw [same]
    simpa only [Test.partial,coordinate_apply] using gBounded i x

theorem strong {d : Nat} (t : Test d) :
    Tendsto (fun n => WithLp.toLp 2
      ((smoothedTest t.value t.compact (source_support t) (kernel d n)).value,
       (smoothedTest t.value t.compact (source_support t) (kernel d n)).gradientValue))
      atTop (𝓝 (WithLp.toLp 2 (t.value,t.gradientValue) : Pair d)) := by
  obtain ⟨M,G,positive,gPositive,bounded,gBounded⟩ := envelopes t
  exact graph_tendsto t.isWeakGradient t.compact (source_support t) (derivative_support t)
    positive bounded gPositive gBounded

theorem interior_member {d : Nat} (t : Test d) {domain : Set (Point d)}
    (openDomain : IsOpen domain) (contained : tsupport t.function⊆domain) :
    (WithLp.toLp 2 (t.value,t.gradientValue) : Pair d)∈(raw d domain).topologicalClosure := by
  obtain ⟨M,G,positive,gPositive,bounded,gBounded⟩ := envelopes t
  exact mem_dirichlet_of_compact_support t.isWeakGradient t.compact openDomain contained
    (source_support t) (derivative_support t) positive bounded gPositive gBounded

def seed (d : Nat) : Test d := kernel d 0

theorem seed_nonzero (d : Nat) : (seed d).value≠0 := by
  intro zero
  have agrees := (seed d).value_ae
  rw [zero] at agrees
  have aeZero : (seed d).function=ᵐ[GeoLean.FEM.DirichletGraph.measure d] (0 : Point d → ℝ) :=
    agrees.symm.trans (Lp.coeFn_zero ℝ 2 (GeoLean.FEM.DirichletGraph.measure d))
  have impossible := integral_congr_ae aeZero
  change (∫ x,(kernel d 0).function x ∂GeoLean.FEM.DirichletGraph.measure d)=∫ x,(0 : ℝ) ∂GeoLean.FEM.DirichletGraph.measure d at impossible
  rw [kernel_mass,integral_zero] at impossible
  norm_num at impossible

theorem seed_inside (d : Nat) : tsupport (seed d).function⊆Metric.ball 0 2 := by
  rw [seed,kernel_support]
  intro x member
  have size : dist x 0≤(1 : ℝ) := by simpa [radius] using member
  exact lt_of_le_of_lt size (by norm_num)

namespace Dim2

theorem nonzero_source : (seed 1).value≠0 := seed_nonzero 1

theorem derivative_certified : IsWeakGradient (seed 1).value (seed 1).gradientValue :=
  (seed 1).isWeakGradient

theorem strong_approximation :
    Tendsto (fun n => WithLp.toLp 2
      ((smoothedTest (seed 1).value (seed 1).compact (source_support (seed 1)) (kernel 1 n)).value,
       (smoothedTest (seed 1).value (seed 1).compact (source_support (seed 1)) (kernel 1 n)).gradientValue))
      atTop (𝓝 (WithLp.toLp 2 ((seed 1).value,(seed 1).gradientValue) : Pair 1)) :=
  strong (seed 1)

def state : Space 1 (Metric.ball 0 2) :=
  ⟨WithLp.toLp 2 ((seed 1).value,(seed 1).gradientValue),
    interior_member (seed 1) Metric.isOpen_ball (seed_inside 1)⟩

theorem actual_value : values (Metric.ball 0 2) state=(seed 1).value := rfl

theorem actual_gradient : gradients (Metric.ball 0 2) state=(seed 1).gradientValue := rfl

theorem nonzero_state : values (Metric.ball 0 2) state≠0 := nonzero_source

#print axioms GeoLean.RegularizationExamples.Dim2.nonzero_source
#print axioms GeoLean.RegularizationExamples.Dim2.derivative_certified
#print axioms GeoLean.RegularizationExamples.Dim2.strong_approximation
#print axioms GeoLean.RegularizationExamples.Dim2.actual_value
#print axioms GeoLean.RegularizationExamples.Dim2.actual_gradient
#print axioms GeoLean.RegularizationExamples.Dim2.nonzero_state
end Dim2

namespace Dim3

theorem nonzero_source : (seed 2).value≠0 := seed_nonzero 2

theorem derivative_certified : IsWeakGradient (seed 2).value (seed 2).gradientValue :=
  (seed 2).isWeakGradient

theorem strong_approximation :
    Tendsto (fun n => WithLp.toLp 2
      ((smoothedTest (seed 2).value (seed 2).compact (source_support (seed 2)) (kernel 2 n)).value,
       (smoothedTest (seed 2).value (seed 2).compact (source_support (seed 2)) (kernel 2 n)).gradientValue))
      atTop (𝓝 (WithLp.toLp 2 ((seed 2).value,(seed 2).gradientValue) : Pair 2)) :=
  strong (seed 2)

def state : Space 2 (Metric.ball 0 2) :=
  ⟨WithLp.toLp 2 ((seed 2).value,(seed 2).gradientValue),
    interior_member (seed 2) Metric.isOpen_ball (seed_inside 2)⟩

theorem actual_value : values (Metric.ball 0 2) state=(seed 2).value := rfl

theorem actual_gradient : gradients (Metric.ball 0 2) state=(seed 2).gradientValue := rfl

theorem nonzero_state : values (Metric.ball 0 2) state≠0 := nonzero_source

#print axioms GeoLean.RegularizationExamples.Dim3.nonzero_source
#print axioms GeoLean.RegularizationExamples.Dim3.derivative_certified
#print axioms GeoLean.RegularizationExamples.Dim3.strong_approximation
#print axioms GeoLean.RegularizationExamples.Dim3.actual_value
#print axioms GeoLean.RegularizationExamples.Dim3.actual_gradient
#print axioms GeoLean.RegularizationExamples.Dim3.nonzero_state
end Dim3

end
end GeoLean.RegularizationExamples
