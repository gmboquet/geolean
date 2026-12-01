import GeoLean.FEM.MixedSquareQoI

/-! A conforming bilinear trial on the registered mixed square. Its gradient
is affine on both source triangles, so the existing polynomial moments apply. -/
namespace GeoLean.FEM.MixedSquareBilinear

open MeasureTheory
open scoped InnerProductSpace
open GeoLean.FEM.SimplexIntegration
open GeoLean.FEM.MixedSquareProblem
open GeoLean.FEM.AnisotropicSource (Packet)

noncomputable section

def field (amplitude : ℝ) (x : Point) : ℝ :=
  amplitude * x 0 * x 1

private theorem field_smooth (amplitude : ℝ) : ContDiff ℝ 1 (field amplitude) :=
  (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).mul (contDiff_apply ℝ ℝ 1)

private theorem field_zero (amplitude : ℝ) : E2ETwoCellBalance.ZeroDirichletTrace (field amplitude) := by
  intro time _
  simp [field]

def trial (amplitude : ℝ) : Space :=
  embedRaw (ofSmooth (field amplitude) (field_smooth amplitude) (field_zero amplitude))

theorem values_trial (amplitude : ℝ) :
    (values (trial amplitude) : Point → ℝ) =ᵐ[measure] field amplitude :=
  (continuous_memLp (field_smooth amplitude).continuous).coeFn_toLp

private theorem field_gradient (amplitude : ℝ) (x : Point) :
    smoothGradient (field amplitude) x =
      CartesianBridge.toVector 1 ![amplitude * x 1, amplitude * x 0] := by
  let first : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let second : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have derivative := ((first.hasFDerivAt (x := x)).const_mul amplitude).mul
    (second.hasFDerivAt (x := x))
  change HasFDerivAt (field amplitude) _ x at derivative
  unfold smoothGradient
  congr 1
  funext coordinate
  simp only [cartesianGradient, coordinateDerivative, derivative.fderiv]
  fin_cases coordinate <;> simp [first, second, mul_comm]

theorem gradients_trial (amplitude : ℝ) :
    (gradients (trial amplitude) : Point → Vector) =ᵐ[measure]
      fun x => CartesianBridge.toVector 1 ![amplitude * x 1, amplitude * x 0] := by
  have original :
      (gradients (trial amplitude) : Point → Vector) =ᵐ[measure] smoothGradient (field amplitude) :=
    (continuous_memLp (smoothGradient_continuous (field_smooth amplitude))).coeFn_toLp
  filter_upwards [original] with x value
  exact value.trans (field_gradient amplitude x)

theorem source_eq_of_loads {first second : Packet} (same : first.model.loads = second.model.loads) :
    source first = source second := by
  apply Lp.ext
  filter_upwards [source_ae first, source_ae second] with point actualFirst actualSecond
  simp only [actualFirst, actualSecond, E2ETwoCellBalance.volumeLoad, E2ETwoCellBalance.cellLoad, same]

theorem source_zero_of_loads {packet : Packet} (zero : packet.model.loads = [0, 0]) :
    source packet = 0 := by
  have zeroAt (cell : Fin 2) : E2ETwoCellBalance.cellLoad packet cell = 0 := by
    fin_cases cell <;> simp [E2ETwoCellBalance.cellLoad, zero]
  apply Lp.ext
  filter_upwards [source_ae packet, Lp.coeFn_zero ℝ 2 measure] with point actual baseline
  rw [actual, baseline]
  simp [E2ETwoCellBalance.volumeLoad, SeparatedMesh.field, zeroAt]

#print axioms values_trial
#print axioms gradients_trial
#print axioms source_eq_of_loads
#print axioms source_zero_of_loads

end
end GeoLean.FEM.MixedSquareBilinear
