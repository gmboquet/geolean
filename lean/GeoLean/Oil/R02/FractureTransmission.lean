import GeoLean.FEM.AnisotropicSource
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring

/-! Exact normal pressure transmission across one selected matrix-fracture face.
The admissibility of the normal series discretization, physical geometry and
the phase mobility basis are premises of this finite model. -/
namespace GeoLean.Oil.R02.FractureTransmission

open GeoLean.FEM.AnisotropicSource (Mat2 Vec2 materialDeterminant)

def TensorValid (tensor : Mat2) : Prop :=
  tensor.b = tensor.c ∧ 0 < tensor.a ∧ 0 < materialDeterminant tensor

instance (tensor : Mat2) : Decidable (TensorValid tensor) := by
  unfold TensorValid
  infer_instance

def NormalValid (normal : Vec2) : Prop := normal.x ^ 2 + normal.y ^ 2 = 1

instance (normal : Vec2) : Decidable (NormalValid normal) := by
  unfold NormalValid
  infer_instance

def normalPermeability (tensor : Mat2) (normal : Vec2) : ℚ :=
  normal.x * (tensor.a * normal.x + tensor.b * normal.y) +
    normal.y * (tensor.c * normal.x + tensor.d * normal.y)

/-- Sylvester's two positive minors imply positivity on the exact face normal,
including the off-diagonal contribution. -/
theorem normal_permeability_positive {tensor : Mat2} {normal : Vec2}
    (material : TensorValid tensor) (orientation : NormalValid normal) :
    0 < normalPermeability tensor normal := by
  obtain ⟨symmetric, first, determinant⟩ := material
  have decomposition :
      tensor.a * normalPermeability tensor normal =
        (tensor.a * normal.x + tensor.b * normal.y) ^ 2 + materialDeterminant tensor * normal.y ^ 2 := by
    unfold normalPermeability materialDeterminant
    rw [← symmetric]
    ring
  have scaled : 0 < tensor.a * normalPermeability tensor normal := by
    rw [decomposition]
    by_cases vertical : normal.y = 0
    · have horizontal : normal.x ≠ 0 := by
        intro zero
        simp [NormalValid, vertical, zero] at orientation
      simpa [vertical] using (sq_pos_iff.mpr (mul_ne_zero first.ne' horizontal))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos determinant (sq_pos_iff.mpr vertical))
  exact (mul_pos_iff_of_pos_left first).mp scaled

structure HalfCell where
  cell : String
  facies : String
  distance : ℚ
  tensor : Mat2
  deriving DecidableEq, Repr

structure Face where
  mesh : String
  face : String
  fracture : String
  normal : Vec2
  area : ℚ
  left : HalfCell
  right : HalfCell
  thickness : ℚ
  fracturePermeability : ℚ
  deriving DecidableEq, Repr

def Face.Valid (face : Face) : Prop :=
  (face.left.cell ≠ face.right.cell ∧ NormalValid face.normal ∧
    TensorValid face.left.tensor ∧ TensorValid face.right.tensor) ∧
  0 < face.area ∧ 0 < face.left.distance ∧ 0 < face.right.distance ∧
    0 < face.thickness ∧ 0 < face.fracturePermeability

instance (face : Face) : Decidable face.Valid := by
  unfold Face.Valid
  infer_instance

def Face.leftResistance (face : Face) : ℚ :=
  face.left.distance / normalPermeability face.left.tensor face.normal

def Face.rightResistance (face : Face) : ℚ :=
  face.right.distance / normalPermeability face.right.tensor face.normal

def Face.fractureResistance (face : Face) : ℚ := face.thickness / face.fracturePermeability

def Face.resistance (face : Face) : ℚ := face.leftResistance + face.fractureResistance + face.rightResistance

theorem Face.resistance_positive {face : Face} (valid : face.Valid) :
    0 < face.resistance := by
  obtain ⟨⟨_, orientation, leftTensor, rightTensor⟩, _, left, right, thickness, permeability⟩ := valid
  exact add_pos (add_pos (div_pos left (normal_permeability_positive leftTensor orientation))
    (div_pos thickness permeability)) (div_pos right (normal_permeability_positive rightTensor orientation))

structure Pressure where
  left : ℚ
  right : ℚ

structure Report where
  leftOutflow : ℚ
  rightOutflow : ℚ
  beforeFracture : ℚ
  afterFracture : ℚ
  deriving DecidableEq, Repr

def Face.density (face : Face) (pressure : Pressure) : ℚ :=
  (pressure.left - pressure.right) / face.resistance

def Face.calculate (face : Face) (pressure : Pressure) : Report :=
  let density := face.density pressure
  let rate := face.area * density
  let before := pressure.left - density * face.leftResistance
  ⟨rate, -rate, before, before - density * face.fractureResistance⟩

private theorem density_drop {face : Face} (valid : face.Valid) (pressure : Pressure) :
    face.density pressure * face.resistance = pressure.left - pressure.right :=
  div_mul_cancel₀ _ (face.resistance_positive valid).ne'

theorem pressure_split {face : Face} (valid : face.Valid) (pressure : Pressure) :
    pressure.left - (face.calculate pressure).beforeFracture = face.density pressure * face.leftResistance ∧
      (face.calculate pressure).beforeFracture - (face.calculate pressure).afterFracture =
        face.density pressure * face.fractureResistance ∧
      (face.calculate pressure).afterFracture - pressure.right = face.density pressure * face.rightResistance := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Face.calculate]
    ring
  · simp only [Face.calculate]
    ring
  · calc
      _ = (pressure.left - pressure.right) -
          face.density pressure * (face.leftResistance + face.fractureResistance) := by simp only [Face.calculate]; ring
      _ = _ := by rw [← density_drop valid pressure, Face.resistance]; ring

theorem pressure_work {face : Face} (valid : face.Valid) (pressure : Pressure) :
    (pressure.left - pressure.right) * (face.calculate pressure).leftOutflow =
      face.area * face.resistance * (face.density pressure) ^ 2 := by
  simp only [Face.calculate]
  rw [← density_drop valid pressure]
  ring

def accepts (selected submitted : Face) (pressure : Pressure) (report : Report) : Bool :=
  decide (submitted = selected ∧ selected.Valid ∧ report = selected.calculate pressure)

/-- Retain the exact selected face, both outward rates, the three pressure
drops and the nonnegative dissipated pressure work. -/
theorem checked_face {selected submitted : Face} {pressure : Pressure} {report : Report}
    (accepted : accepts selected submitted pressure report = true) :
    submitted = selected ∧ selected.Valid ∧ report = selected.calculate pressure ∧
      report.leftOutflow + report.rightOutflow = 0 ∧
      (pressure.left - report.beforeFracture = selected.density pressure * selected.leftResistance ∧
        report.beforeFracture - report.afterFracture = selected.density pressure * selected.fractureResistance ∧
        report.afterFracture - pressure.right = selected.density pressure * selected.rightResistance) ∧
      0 ≤ (pressure.left - pressure.right) * report.leftOutflow := by
  obtain ⟨same, valid, exactReport⟩ := of_decide_eq_true accepted
  refine ⟨same, valid, exactReport, ?_, ?_, ?_⟩
  · simp [exactReport, Face.calculate]
  · rw [exactReport]
    exact pressure_split valid pressure
  · rw [exactReport, pressure_work valid pressure]
    exact mul_nonneg (mul_nonneg valid.2.1.le (selected.resistance_positive valid).le) (sq_nonneg _)

end GeoLean.Oil.R02.FractureTransmission
