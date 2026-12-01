import GeoLean.FEM.MixedSquareProblem
import GeoLean.FEM.AnisotropicReliability

/-! Exact L² moments of affine vector fields on the registered mixed square.
The components are physical Cartesian components, evaluated as polynomials
in each original cell's reference coordinates. -/
namespace GeoLean.FEM.MixedSquareAffineMoments

open MeasureTheory Set
open scoped InnerProductSpace
open GeoLean.FEM.SimplexIntegration
open GeoLean.FEM.MixedSquareProblem
open GeoLean.FEM.E2ETwoCellBalance (mesh meshVertices)
open GeoLean.FEM.AnisotropicSource (Packet)

/-- Coefficient indices are cell, physical component, then constant/x/y. -/
abbrev Coefficients := Fin 2 → Fin 2 → Fin 3 → ℚ

def scalarPairMoment (a b : Fin 3 → ℚ) : ℚ :=
  polynomialMoment (fun p : Fin 3 × Fin 3 => a p.1 * b p.2)
    (fun p j => affinePowers 2 p.1 j + affinePowers 2 p.2 j) (fun _ => 0)

def pairMoment (a b : Coefficients) : ℚ :=
  ∑ cell, ∑ j, scalarPairMoment (a cell j) (b cell j)

def normMoment (a : Coefficients) : ℚ := pairMoment a a

noncomputable section

def cellField (a : Coefficients) (cell : Fin 2) (point : Point) : Vector :=
  CartesianBridge.toVector 1 (fun j =>
    polynomialValue (a cell j) (affinePowers 2) (fun _ => 0) ((mesh.cell cell).inverse point))

def OnCells (field : Gradients) (a : Coefficients) : Prop :=
  ∀ cell, (field : Point → Vector) =ᵐ[volume.restrict (mesh.cell cell).domain] cellField a cell

private theorem scalar_pair_integral (a b : Fin 3 → ℚ) (cell : Fin 2) :
    (∫ x in (mesh.cell cell).domain,
      polynomialValue a (affinePowers 2) (fun _ => 0) ((mesh.cell cell).inverse x) *
      polynomialValue b (affinePowers 2) (fun _ => 0) ((mesh.cell cell).inverse x)) =
    (scalarPairMoment a b : ℝ) := by
  simp_rw [weighted_polynomial_product]
  rw [Cell.polynomial_integral, E2ETwoCellBalance.jacobian_one, one_mul]
  rfl

private theorem cell_inner_integral (a b : Coefficients) (cell : Fin 2) :
    (∫ x in (mesh.cell cell).domain, ⟪cellField a cell x, cellField b cell x⟫_ℝ) =
      ((∑ j, scalarPairMoment (a cell j) (b cell j) : ℚ) : ℝ) := by
  have polynomial (c : Coefficients) (j : Fin 2) : Continuous (fun x =>
      polynomialValue (c cell j) (affinePowers 2) (fun _ => 0) ((mesh.cell cell).inverse x)) :=
    (polynomialValue_continuous _ _ _).comp (mesh.cell cell).homeomorph.symm.continuous
  have represented (x : Point) : ⟪cellField a cell x, cellField b cell x⟫_ℝ = ∑ j,
      polynomialValue (a cell j) (affinePowers 2) (fun _ => 0) ((mesh.cell cell).inverse x) *
      polynomialValue (b cell j) (affinePowers 2) (fun _ => 0) ((mesh.cell cell).inverse x) := by
    simp [cellField, PiLp.inner_apply, CartesianBridge.toVector_apply, RCLike.inner_apply, mul_comm]
  simp_rw [represented]
  rw [integral_finset_sum _ (fun j _ => ((polynomial a j).mul (polynomial b j)).continuousOn.integrableOn_compact
    (mesh.cell cell).domain_compact), Rat.cast_sum]
  simp_rw [scalar_pair_integral]

/-- A.e. correspondence on the two physical cells yields the exact real
inner product. Shared facets are already handled by the mesh partition. -/
theorem pairing_of_ae {first second : Gradients} {a b : Coefficients}
    (firstAgrees : OnCells first a) (secondAgrees : OnCells second b) :
    ⟪first, second⟫_ℝ = (pairMoment a b : ℝ) := by
  let integrand := fun point : Point => ⟪(first : Point → Vector) point, (second : Point → Vector) point⟫_ℝ
  have integrable (cell : Fin 2) : IntegrableOn integrand (mesh.cell cell).domain :=
    (L2.integrable_inner first second).mono_measure (cell_measure_le cell)
  rw [L2.inner_def]
  change (∫ x, integrand x ∂measure) = _
  rw [MixedSquareProblem.measure, ← E2ETwoCellBalance.domain_eq_square, mesh.integral_sum _ integrable]
  simp only [pairMoment, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro cell _
  have represented : integrand =ᵐ[volume.restrict (mesh.cell cell).domain]
      fun x => ⟪cellField a cell x, cellField b cell x⟫_ℝ := by
    filter_upwards [firstAgrees cell, secondAgrees cell] with x left right
    simp only [integrand, left, right]
  rw [integral_congr_ae represented, cell_inner_integral, Rat.cast_sum]

theorem norm_sq_of_ae {field : Gradients} {a : Coefficients} (agrees : OnCells field a) :
    ‖field‖^2 = (normMoment a : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  exact pairing_of_ae agrees agrees

/-- Convert affine formulas in physical coordinates using the exact vertices
in the admitted cell order, without rotating the physical vector components. -/
def ofPhysical (a : Coefficients) : Coefficients := fun cell j =>
  Fin.cons (a cell j 0 + ∑ k : Fin 2, a cell j k.succ * meshVertices cell 0 k)
    (fun t => ∑ k : Fin 2, a cell j k.succ * rationalEdges (meshVertices cell) k t)

theorem cellField_ofPhysical (a : Coefficients) (cell : Fin 2) (x : Point) :
    cellField (ofPhysical a) cell x = CartesianBridge.toVector 1 (fun j =>
      (a cell j 0 : ℝ) + ∑ k : Fin 2, (a cell j k.succ : ℝ) * x k) := by
  let y := (mesh.cell cell).inverse x
  have physicalCoordinate (k : Fin 2) : x k = (meshVertices cell 0 k : ℝ) +
      ∑ t : Fin 2, (rationalEdges (meshVertices cell) k t : ℝ) * y t := by
    calc
      x k = (mesh.cell cell).map y k := congrFun ((mesh.cell cell).map_inverse x).symm k
      _ = _ := by
        have origin : (mesh.cell cell).origin k = (meshVertices cell 0 k : ℝ) := by
          rw [E2ETwoCellBalance.mesh_cells]
          rfl
        have linear : (mesh.cell cell).linear y k = ∑ t : Fin 2,
            (rationalEdges (meshVertices cell) k t : ℝ) * y t := by
          rw [E2ETwoCellBalance.mesh_cells]
          exact Cell.rational_linear_apply _ _ _ _
        rw [Cell.map_apply, ← Cell.linear_apply, Pi.add_apply, origin, linear]
  apply congrArg (CartesianBridge.toVector 1)
  funext j
  rw [affinePolynomial_value]
  simp only [ofPhysical, Fin.cons_zero, Fin.cons_succ, Rat.cast_add, Rat.cast_sum, Rat.cast_mul]
  simp_rw [physicalCoordinate]
  simp only [Fin.sum_univ_two, y]
  ring

def constant (weights : Fin 2 → Fin 2 → ℚ) : Coefficients :=
  fun cell j => Fin.cons (weights cell j) (fun _ => 0)

theorem cellField_constant (weights : Fin 2 → Fin 2 → ℚ) (cell : Fin 2) (x : Point) :
    cellField (constant weights) cell x = CartesianBridge.toVector 1 (fun j => (weights cell j : ℝ)) := by
  apply congrArg (CartesianBridge.toVector 1)
  funext j
  simp [constant, affinePolynomial_value]

/-- A physical RT0 flux has a constant offset and the same scalar drift
on each coordinate. Pull both terms through the selected cell coordinates. -/
def packetFluxCoefficients (packet : Packet) : Coefficients :=
  ofPhysical (fun cell j => Fin.cons (E2ETwoCellBalance.physicalOffset packet cell j)
    (fun k => if k = j then E2ETwoCellBalance.drift packet cell else 0))

theorem packet_flux_onCells (packet : Packet) : OnCells (flux packet) (packetFluxCoefficients packet) := by
  intro cell
  filter_upwards [ae_mono (cell_measure_le cell) (flux_ae packet),
    mesh.field_ae_cell (rationalRT0Family (E2ETwoCellBalance.physicalOffset packet)
      (E2ETwoCellBalance.drift packet)) cell] with x value localValue
  rw [value]
  change CartesianBridge.toVector 1 (mesh.field _ x) = cellField _ cell x
  rw [localValue, packetFluxCoefficients, cellField_ofPhysical]
  apply congrArg (CartesianBridge.toVector 1)
  funext j
  fin_cases j <;> simp [rationalRT0Family, rt0Flux, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]

theorem OnCells.sub {first second : Gradients} {a b : Coefficients}
    (left : OnCells first a) (right : OnCells second b) : OnCells (first - second) (a - b) := by
  intro cell
  filter_upwards [ae_mono (cell_measure_le cell) (Lp.coeFn_sub first second), left cell, right cell]
    with x difference firstValue secondValue
  rw [difference, Pi.sub_apply, firstValue, secondValue]
  simp only [cellField, ← map_sub]
  apply congrArg (CartesianBridge.toVector 1)
  funext j
  simp only [Pi.sub_apply, affinePolynomial_value, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  ring

#print axioms pairing_of_ae
#print axioms norm_sq_of_ae
#print axioms cellField_ofPhysical
#print axioms cellField_constant
#print axioms packet_flux_onCells
#print axioms OnCells.sub

end
end GeoLean.FEM.MixedSquareAffineMoments
