import Mathlib.Tactic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Bounded affine physical charts and their real geometric transport.

The two-axis chart includes exact transport of measures, real integrals and
coordinate derivatives. The rational diffusion identity gives a pointwise
weak-form density law. -/
namespace GeoLean.General.PhysicalChart
open MeasureTheory
open scoped Matrix

structure Vector2 where
  x : ℚ
  y : ℚ
  deriving DecidableEq, Repr

structure Matrix2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq, Repr

@[ext] theorem Vector2.ext {left right : Vector2}
    (x : left.x = right.x) (y : left.y = right.y) : left = right := by
  cases left
  cases right
  simp_all

@[ext] theorem Matrix2.ext {left right : Matrix2}
    (a : left.a = right.a) (b : left.b = right.b)
    (c : left.c = right.c) (d : left.d = right.d) : left = right := by
  cases left
  cases right
  simp_all

def Matrix2.det (m : Matrix2) : ℚ := m.a * m.d - m.b * m.c

def Matrix2.transpose (m : Matrix2) : Matrix2 := ⟨m.a, m.c, m.b, m.d⟩

def Matrix2.mul (left right : Matrix2) : Matrix2 where
  a := left.a * right.a + left.b * right.c
  b := left.a * right.b + left.b * right.d
  c := left.c * right.a + left.d * right.c
  d := left.c * right.b + left.d * right.d

def Matrix2.scale (factor : ℚ) (m : Matrix2) : Matrix2 :=
  ⟨factor * m.a, factor * m.b, factor * m.c, factor * m.d⟩

def Matrix2.identity : Matrix2 := ⟨1, 0, 0, 1⟩

def Matrix2.apply (m : Matrix2) (v : Vector2) : Vector2 :=
  ⟨m.a * v.x + m.b * v.y, m.c * v.x + m.d * v.y⟩

def Matrix2.covectorApply (m : Matrix2) (g : Vector2) : Vector2 :=
  m.transpose.apply g

def Vector2.sub (left right : Vector2) : Vector2 := ⟨left.x - right.x, left.y - right.y⟩

def Vector2.dot (left right : Vector2) : ℚ := left.x * right.x + left.y * right.y

def Matrix2.bilinear (m : Matrix2) (left right : Vector2) : ℚ := left.dot (m.apply right)

def Matrix2.inverse (m : Matrix2) : Matrix2 :=
  ⟨m.d / m.det, -m.b / m.det, -m.c / m.det, m.a / m.det⟩

theorem Matrix2.inverse_mul (m : Matrix2) (nonzero : m.det ≠ 0) :
    m.inverse.mul m = Matrix2.identity := by
  rcases m with ⟨a, b, c, d⟩
  simp only [inverse, mul, identity]
  apply Matrix2.ext <;> simp only <;> field_simp [nonzero] <;> simp only [det] at * <;> ring

theorem Matrix2.mul_inverse (m : Matrix2) (nonzero : m.det ≠ 0) :
    m.mul m.inverse = Matrix2.identity := by
  rcases m with ⟨a, b, c, d⟩
  simp only [inverse, mul, identity]
  apply Matrix2.ext <;> simp only <;> field_simp [nonzero] <;> simp only [det] at * <;> ring

structure Chart where
  matrix : Matrix2
  translation : Vector2
  jacobian_nonzero : matrix.det ≠ 0

/-- The forward map is x = A ξ + t. -/
def Chart.map (chart : Chart) (source : Vector2) : Vector2 where
  x := (chart.matrix.apply source).x + chart.translation.x
  y := (chart.matrix.apply source).y + chart.translation.y

/-- The exact rational affine entries act on real coordinates. -/
def Chart.realMap (chart : Chart) (source : ℝ × ℝ) : ℝ × ℝ :=
  ((chart.matrix.a : ℝ) * source.1 + (chart.matrix.b : ℝ) * source.2 + (chart.translation.x : ℝ),
   (chart.matrix.c : ℝ) * source.1 + (chart.matrix.d : ℝ) * source.2 + (chart.translation.y : ℝ))

theorem Chart.realMap_rational (chart : Chart) (source : Vector2) :
    chart.realMap ((source.x : ℝ), (source.y : ℝ)) =
      (((chart.map source).x : ℝ), ((chart.map source).y : ℝ)) := by
  simp [Chart.realMap, Chart.map, Matrix2.apply]

theorem Chart.continuous_realMap (chart : Chart) : Continuous chart.realMap := by
  unfold Chart.realMap
  fun_prop

/-- Push the selected source measure forward along the actual real chart. -/
noncomputable def Chart.pushforward (chart : Chart) (source : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  Measure.map chart.realMap source

theorem Chart.pushforward_apply (chart : Chart) (source : Measure (ℝ × ℝ))
    {target : Set (ℝ × ℝ)} (measurable : MeasurableSet target) :
    chart.pushforward source target = source (chart.realMap ⁻¹' target) :=
  Measure.map_apply chart.continuous_realMap.measurable measurable

theorem Chart.pushforward_null_iff (chart : Chart) (source : Measure (ℝ × ℝ))
    {target : Set (ℝ × ℝ)} (measurable : MeasurableSet target) :
    chart.pushforward source target = 0 ↔ source (chart.realMap ⁻¹' target) = 0 := by
  rw [chart.pushforward_apply source measurable]

/-- A physically integrable field has an integrable pullback on the selected source measure. -/
theorem Chart.integrable_pullback (chart : Chart) (source : Measure (ℝ × ℝ))
    (field : ℝ × ℝ → ℝ) (integrable : Integrable field (chart.pushforward source)) :
    Integrable (fun point => field (chart.realMap point)) source :=
  (integrable_map_measure integrable.aestronglyMeasurable
    chart.continuous_realMap.measurable.aemeasurable).mp integrable

theorem Chart.integral_pushforward (chart : Chart) (source : Measure (ℝ × ℝ))
    (field : ℝ × ℝ → ℝ) (integrable : Integrable field (chart.pushforward source)) :
    (∫ point, field point ∂(chart.pushforward source)) = ∫ point, field (chart.realMap point) ∂source :=
  integral_map chart.continuous_realMap.measurable.aemeasurable integrable.aestronglyMeasurable

/-- The original two-axis chart as an exact real matrix and translation. -/
def Chart.realMatrix (chart : Chart) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(chart.matrix.a : ℝ), (chart.matrix.b : ℝ); (chart.matrix.c : ℝ), (chart.matrix.d : ℝ)]

def Chart.realTranslation (chart : Chart) : Fin 2 → ℝ :=
  ![(chart.translation.x : ℝ), (chart.translation.y : ℝ)]

def Chart.realMapFin (chart : Chart) (point : Fin 2 → ℝ) : Fin 2 → ℝ :=
  chart.realMatrix.mulVec point + chart.realTranslation

theorem Chart.realMapFin_pair (chart : Chart) (point : Fin 2 → ℝ) :
    (chart.realMapFin point 0, chart.realMapFin point 1) = chart.realMap (point 0, point 1) := by
  simp [Chart.realMapFin, Chart.realMap, Chart.realMatrix, Chart.realTranslation,
    dotProduct, Fin.sum_univ_two]

theorem Chart.realMatrix_det (chart : Chart) :
    chart.realMatrix.det = (chart.matrix.det : ℝ) := by
  simp [Chart.realMatrix, Matrix.det_fin_two_of, Matrix2.det]

theorem Chart.realMatrix_det_ne_zero (chart : Chart) : chart.realMatrix.det ≠ 0 := by
  rw [chart.realMatrix_det]
  exact_mod_cast chart.jacobian_nonzero

theorem Chart.continuous_realMapFin (chart : Chart) : Continuous chart.realMapFin := by
  exact (LinearMap.continuous_on_pi chart.realMatrix.toLin').add continuous_const

private theorem map_affine_volume_fin {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) (translation : Fin dimension → ℝ)
    (nonzero : matrix.det ≠ 0) :
    Measure.map (fun point => matrix.mulVec point + translation)
        (volume : Measure (Fin dimension → ℝ)) =
      ENNReal.ofReal |matrix.det⁻¹| • volume := by
  let linear := matrix.toLin'
  let translate : (Fin dimension → ℝ) → Fin dimension → ℝ := fun point => point + translation
  have measurableLinear : Measurable (linear : (Fin dimension → ℝ) → Fin dimension → ℝ) :=
    (LinearMap.continuous_on_pi linear).measurable
  have measurableTranslation : Measurable translate := measurable_id.add measurable_const
  change Measure.map (translate ∘ linear) volume = ENNReal.ofReal |matrix.det⁻¹| • volume
  rw [← Measure.map_map measurableTranslation measurableLinear,
    Real.map_matrix_volume_pi_eq_smul_volume_pi nonzero, Measure.map_smul]
  change ENNReal.ofReal |matrix.det⁻¹| • Measure.map (fun point => point + translation) volume =
    ENNReal.ofReal |matrix.det⁻¹| • volume
  rw [map_add_right_eq_self]

/-- The actual Lebesgue pushforward retains the absolute determinant factor. -/
theorem Chart.map_volume_fin (chart : Chart) :
    Measure.map chart.realMapFin (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal |(chart.matrix.det : ℝ)⁻¹| • volume := by
  simpa only [Chart.realMapFin, chart.realMatrix_det] using
    map_affine_volume_fin chart.realMatrix chart.realTranslation chart.realMatrix_det_ne_zero

private theorem integral_measure_pullback {dimension : Nat}
    (source target : Measure (Fin dimension → ℝ))
    (map : (Fin dimension → ℝ) → Fin dimension → ℝ) (measurable : AEMeasurable map source)
    (factor : ℝ) (scaling : Measure.map map source = ENNReal.ofReal |factor| • target)
    (field : (Fin dimension → ℝ) → ℝ) (integrable : Integrable field target) :
    Integrable (fun point => field (map point)) source ∧
      (∫ point, field (map point) ∂source) = |factor| * (∫ point, field point ∂target) := by
  have mapped : Integrable field (Measure.map map source) := by
    rw [scaling]
    exact integrable.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_map_measure mapped.aestronglyMeasurable measurable).mp mapped, ?_⟩
  calc
    (∫ point, field (map point) ∂source) = ∫ point, field point ∂(Measure.map map source) :=
      (integral_map measurable mapped.aestronglyMeasurable).symm
    _ = |factor| * (∫ point, field point ∂target) := by
      simp only [scaling, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- Actual Lebesgue integration follows the original affine determinant. -/
theorem Chart.integral_realMapFin_volume (chart : Chart) (field : (Fin 2 → ℝ) → ℝ)
    (integrable : Integrable field volume) :
    Integrable (fun point => field (chart.realMapFin point)) volume ∧
      (∫ point, field (chart.realMapFin point)) =
        |(chart.matrix.det : ℝ)⁻¹| * (∫ point, field point) :=
  integral_measure_pullback volume volume chart.realMapFin chart.continuous_realMapFin.measurable.aemeasurable
    _ chart.map_volume_fin field integrable

/-- The inverse transpose sends a reference covector to physical coordinates. -/
noncomputable def Chart.realPhysicalCovector (chart : Chart) (covector : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  (chart.realMatrix⁻¹).transpose.mulVec covector

private theorem inverse_transpose_cancels {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) (nonzero : matrix.det ≠ 0)
    (covector : Fin dimension → ℝ) :
    matrix.transpose.mulVec ((matrix⁻¹).transpose.mulVec covector) = covector := by
  have inverse : matrix⁻¹ * matrix = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nonzero)
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, inverse, Matrix.transpose_one,
    Matrix.one_mulVec]

theorem Chart.real_covector_pullback (chart : Chart) (covector : Fin 2 → ℝ) :
    chart.realMatrix.transpose.mulVec (chart.realPhysicalCovector covector) = covector :=
  inverse_transpose_cancels chart.realMatrix chart.realMatrix_det_ne_zero covector

private def matrixLinear {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) :
    (Fin dimension → ℝ) →L[ℝ] (Fin dimension → ℝ) :=
  ⟨matrix.toLin', LinearMap.continuous_on_pi matrix.toLin'⟩

/-- The affine chart has the original matrix as its derivative at every point. -/
def Chart.realLinear (chart : Chart) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  matrixLinear chart.realMatrix

theorem Chart.hasFDerivAt_realMapFin (chart : Chart) (point : Fin 2 → ℝ) :
    HasFDerivAt chart.realMapFin chart.realLinear point :=
  chart.realLinear.hasFDerivAt.add_const chart.realTranslation

/-- The derivative of the actual field pullback is the original chain rule. -/
theorem Chart.hasFDerivAt_pullback (chart : Chart) (point : Fin 2 → ℝ)
    (field : (Fin 2 → ℝ) → ℝ) (derivative : (Fin 2 → ℝ) →L[ℝ] ℝ)
    (differentiable : HasFDerivAt field derivative (chart.realMapFin point)) :
    HasFDerivAt (field ∘ chart.realMapFin) (derivative.comp chart.realLinear) point :=
  differentiable.comp point (chart.hasFDerivAt_realMapFin point)

def covectorForm {dimension : Nat} (covector : Fin dimension → ℝ) :
    (Fin dimension → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ covector)

private theorem covectorForm_comp_matrix {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) (covector : Fin dimension → ℝ) :
    (covectorForm covector).comp (matrixLinear matrix) =
      covectorForm (matrix.transpose.mulVec covector) := by
  ext direction
  change dotProduct covector (matrix.mulVec direction) =
    dotProduct (matrix.transpose.mulVec covector) direction
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem Chart.covectorForm_comp (chart : Chart) (covector : Fin 2 → ℝ) :
    (covectorForm covector).comp chart.realLinear =
      covectorForm (chart.realMatrix.transpose.mulVec covector) :=
  covectorForm_comp_matrix chart.realMatrix covector

/-- The reference covector describes the derivative of the actual pulled-back field. -/
theorem Chart.hasFDerivAt_covector_pullback (chart : Chart) (point : Fin 2 → ℝ)
    (field : (Fin 2 → ℝ) → ℝ) (referenceCovector : Fin 2 → ℝ)
    (physicalDerivative : HasFDerivAt field
      (covectorForm (chart.realPhysicalCovector referenceCovector)) (chart.realMapFin point)) :
    HasFDerivAt (field ∘ chart.realMapFin) (covectorForm referenceCovector) point := by
  have derivative := chart.hasFDerivAt_pullback point field _ physicalDerivative
  rwa [chart.covectorForm_comp, chart.real_covector_pullback] at derivative

/-- The real diffusion matrix transforms with the original volume factor. -/
noncomputable def Chart.realPhysicalDiffusion (chart : Chart)
    (diffusion : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  |(chart.matrix.det : ℝ)|⁻¹ • (chart.realMatrix * diffusion * chart.realMatrix.transpose)

private theorem real_diffusion_density_fin {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) (nonzero : matrix.det ≠ 0)
    (diffusion : Matrix (Fin dimension) (Fin dimension) ℝ)
    (left right : Fin dimension → ℝ) :
    |matrix.det| * dotProduct ((matrix⁻¹).transpose.mulVec left)
        ((|matrix.det|⁻¹ • (matrix * diffusion * matrix.transpose)).mulVec
          ((matrix⁻¹).transpose.mulVec right)) =
      dotProduct left (diffusion.mulVec right) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr nonzero), one_mul,
    mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, inverse_transpose_cancels matrix nonzero,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, inverse_transpose_cancels matrix nonzero]

theorem Chart.real_diffusion_density (chart : Chart)
    (diffusion : Matrix (Fin 2) (Fin 2) ℝ) (left right : Fin 2 → ℝ) :
    |(chart.matrix.det : ℝ)| *
        dotProduct (chart.realPhysicalCovector left)
          ((chart.realPhysicalDiffusion diffusion).mulVec (chart.realPhysicalCovector right)) =
      dotProduct left (diffusion.mulVec right) := by
  simpa only [Chart.realPhysicalCovector, Chart.realPhysicalDiffusion, chart.realMatrix_det] using
    real_diffusion_density_fin chart.realMatrix chart.realMatrix_det_ne_zero diffusion left right

structure DiffusionFields (dimension : Nat := 2) where
  operator : (Fin dimension → ℝ) → Matrix (Fin dimension) (Fin dimension) ℝ
  left : (Fin dimension → ℝ) → Fin dimension → ℝ
  right : (Fin dimension → ℝ) → Fin dimension → ℝ

def DiffusionFields.density {dimension : Nat} (fields : DiffusionFields dimension)
    (point : Fin dimension → ℝ) : ℝ :=
  dotProduct (fields.left point) ((fields.operator point).mulVec (fields.right point))

private theorem integral_normalized_density {dimension : Nat}
    (source target : Measure (Fin dimension → ℝ))
    (map : (Fin dimension → ℝ) → Fin dimension → ℝ) (determinant : ℝ) (nonzero : determinant ≠ 0)
    (reference physical : DiffusionFields dimension)
    (pullback : Integrable (fun point => physical.density (map point)) source ∧
      (∫ point, physical.density (map point) ∂source) =
        |determinant⁻¹| * (∫ point, physical.density point ∂target))
    (exactDensity : reference.density =ᵐ[source] fun point => |determinant| * physical.density (map point)) :
    Integrable reference.density source ∧
      (∫ point, reference.density point ∂source) = ∫ point, physical.density point ∂target := by
  refine ⟨(pullback.1.const_mul _).congr exactDensity.symm, ?_⟩
  rw [integral_congr_ae exactDensity, integral_const_mul, pullback.2, abs_inv, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr nonzero), one_mul]

/-- Exact transport of the actual weak-form integral for matched real fields. -/
theorem Chart.integral_diffusion_density (chart : Chart) (reference physical : DiffusionFields 2)
    (operator : ∀ point, physical.operator (chart.realMapFin point) =
      chart.realPhysicalDiffusion (reference.operator point))
    (left : ∀ point, physical.left (chart.realMapFin point) =
      chart.realPhysicalCovector (reference.left point))
    (right : ∀ point, physical.right (chart.realMapFin point) =
      chart.realPhysicalCovector (reference.right point))
    (integrable : Integrable physical.density volume) :
    Integrable reference.density volume ∧
      (∫ point, reference.density point) = ∫ point, physical.density point := by
  have determinant : (chart.matrix.det : ℝ) ≠ 0 := by
    rw [← chart.realMatrix_det]
    exact chart.realMatrix_det_ne_zero
  refine integral_normalized_density volume volume chart.realMapFin _ determinant reference physical
    (chart.integral_realMapFin_volume physical.density integrable) (Filter.Eventually.of_forall ?_)
  intro point
  simpa only [DiffusionFields.density, operator point, left point, right point] using
    (chart.real_diffusion_density (reference.operator point) (reference.left point) (reference.right point)).symm

private noncomputable def affineInverse {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) (translation point : Fin dimension → ℝ) :
    Fin dimension → ℝ :=
  (matrix⁻¹).mulVec (point - translation)

private theorem affineInverse_left {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) (nonzero : matrix.det ≠ 0)
    (translation point : Fin dimension → ℝ) :
    affineInverse matrix translation (matrix.mulVec point + translation) = point := by
  rw [affineInverse, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nonzero), Matrix.one_mulVec]

private theorem affineInverse_right {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) (nonzero : matrix.det ≠ 0)
    (translation point : Fin dimension → ℝ) :
    matrix.mulVec (affineInverse matrix translation point) + translation = point := by
  rw [affineInverse, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nonzero),
    Matrix.one_mulVec, sub_add_cancel]

private theorem continuous_affineInverse {dimension : Nat}
    (matrix : Matrix (Fin dimension) (Fin dimension) ℝ) (translation : Fin dimension → ℝ) :
    Continuous (affineInverse matrix translation) :=
  (LinearMap.continuous_on_pi (matrix⁻¹).toLin').comp (continuous_id.sub continuous_const)

noncomputable def Chart.realInverseMapFin (chart : Chart) (point : Fin 2 → ℝ) : Fin 2 → ℝ :=
  affineInverse chart.realMatrix chart.realTranslation point

theorem Chart.realInverseMapFin_map (chart : Chart) (point : Fin 2 → ℝ) :
    chart.realInverseMapFin (chart.realMapFin point) = point :=
  affineInverse_left chart.realMatrix chart.realMatrix_det_ne_zero chart.realTranslation point

theorem Chart.realMapFin_inverse (chart : Chart) (point : Fin 2 → ℝ) :
    chart.realMapFin (chart.realInverseMapFin point) = point :=
  affineInverse_right chart.realMatrix chart.realMatrix_det_ne_zero chart.realTranslation point

theorem Chart.continuous_realInverseMapFin (chart : Chart) : Continuous chart.realInverseMapFin :=
  continuous_affineInverse chart.realMatrix chart.realTranslation

noncomputable def Chart.realHomeomorphism (chart : Chart) : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) where
  toFun := chart.realMapFin
  invFun := chart.realInverseMapFin
  left_inv := chart.realInverseMapFin_map
  right_inv := chart.realMapFin_inverse
  continuous_toFun := chart.continuous_realMapFin
  continuous_invFun := chart.continuous_realInverseMapFin

private theorem map_restrict_homeomorphism {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (map : X ≃ₜ X) (measure : Measure X) (region : Set X) :
    Measure.map map (measure.restrict region) = (Measure.map map measure).restrict (map '' region) := by
  ext target measurable
  rw [map.measurableEmbedding.map_apply, Measure.restrict_apply (map.continuous.measurable measurable),
    Measure.restrict_apply measurable, map.measurableEmbedding.map_apply,
    Set.preimage_inter, Set.preimage_image_eq _ map.injective]

/-- Original restricted volume transports to the exact real chart image. -/
theorem Chart.map_restrict_volume_fin (chart : Chart) (region : Set (Fin 2 → ℝ)) :
    Measure.map chart.realMapFin (volume.restrict region) =
      ENNReal.ofReal |(chart.matrix.det : ℝ)⁻¹| • volume.restrict (chart.realMapFin '' region) := by
  have mapped := map_restrict_homeomorphism chart.realHomeomorphism volume region
  change Measure.map chart.realMapFin (volume.restrict region) =
    (Measure.map chart.realMapFin volume).restrict (chart.realMapFin '' region) at mapped
  rw [mapped, chart.map_volume_fin, Measure.restrict_smul]

theorem Chart.integral_realMapFin_restrict_volume (chart : Chart) (region : Set (Fin 2 → ℝ))
    (field : (Fin 2 → ℝ) → ℝ)
    (integrable : IntegrableOn field (chart.realMapFin '' region)) :
    IntegrableOn (fun point => field (chart.realMapFin point)) region ∧
      (∫ point in region, field (chart.realMapFin point)) =
        |(chart.matrix.det : ℝ)⁻¹| * (∫ point in chart.realMapFin '' region, field point) :=
  integral_measure_pullback (volume.restrict region) (volume.restrict (chart.realMapFin '' region))
    chart.realMapFin chart.continuous_realMapFin.measurable.aemeasurable _ (chart.map_restrict_volume_fin region)
    field integrable

theorem Chart.integral_diffusion_density_on (chart : Chart) (region : Set (Fin 2 → ℝ))
    (measurable : MeasurableSet region) (reference physical : DiffusionFields 2)
    (operator : ∀ point ∈ region, physical.operator (chart.realMapFin point) =
      chart.realPhysicalDiffusion (reference.operator point))
    (left : ∀ point ∈ region, physical.left (chart.realMapFin point) =
      chart.realPhysicalCovector (reference.left point))
    (right : ∀ point ∈ region, physical.right (chart.realMapFin point) =
      chart.realPhysicalCovector (reference.right point))
    (integrable : IntegrableOn physical.density (chart.realMapFin '' region)) :
    IntegrableOn reference.density region ∧
      (∫ point in region, reference.density point) =
        ∫ point in chart.realMapFin '' region, physical.density point := by
  have determinant : (chart.matrix.det : ℝ) ≠ 0 := by
    rw [← chart.realMatrix_det]
    exact chart.realMatrix_det_ne_zero
  refine integral_normalized_density (volume.restrict region) (volume.restrict (chart.realMapFin '' region))
    chart.realMapFin _ determinant reference physical
    (chart.integral_realMapFin_restrict_volume region physical.density integrable) ?_
  filter_upwards [ae_restrict_mem measurable] with point member
  simpa only [DiffusionFields.density, operator point member, left point member, right point member] using
    (chart.real_diffusion_density (reference.operator point) (reference.left point) (reference.right point)).symm

def Chart.inverseMap (chart : Chart) (physical : Vector2) : Vector2 :=
  chart.matrix.inverse.apply (physical.sub chart.translation)

theorem Chart.inverseMap_map (chart : Chart) (source : Vector2) :
    chart.inverseMap (chart.map source) = source := by
  rcases chart with ⟨⟨a, b, c, d⟩, ⟨tx, ty⟩, nonzero⟩
  rcases source with ⟨x, y⟩
  simp only [inverseMap, map, Matrix2.apply, Vector2.sub, Matrix2.inverse]
  apply Vector2.ext <;> simp only <;> field_simp [nonzero] <;> simp only [Matrix2.det] at * <;> ring

def Chart.absoluteJacobian (chart : Chart) : ℚ := |chart.matrix.det|

theorem Chart.absoluteJacobian_nonzero (chart : Chart) : chart.absoluteJacobian ≠ 0 := by
  exact abs_ne_zero.mpr chart.jacobian_nonzero

/-- Total volume transport uses the absolute Jacobian; signed volume retains orientation. -/
def Chart.physicalVolume (chart : Chart) (sourceVolume : ℚ) : ℚ :=
  chart.absoluteJacobian * sourceVolume

def Chart.signedPhysicalVolume (chart : Chart) (sourceVolume : ℚ) : ℚ :=
  chart.matrix.det * sourceVolume

theorem Chart.physicalVolume_eq (chart : Chart) (sourceVolume : ℚ) :
    chart.physicalVolume sourceVolume = chart.absoluteJacobian * sourceVolume := rfl

theorem Chart.signedPhysicalVolume_eq (chart : Chart) (sourceVolume : ℚ) :
    chart.signedPhysicalVolume sourceVolume = chart.matrix.det * sourceVolume := rfl

theorem Chart.signed_volume_orientation (chart : Chart) (sourceVolume : ℚ) :
    (0 < chart.matrix.det → chart.signedPhysicalVolume sourceVolume = chart.physicalVolume sourceVolume) ∧
    (chart.matrix.det < 0 → chart.signedPhysicalVolume sourceVolume = -chart.physicalVolume sourceVolume) := by
  constructor
  · intro positive
    unfold signedPhysicalVolume physicalVolume absoluteJacobian
    rw [abs_of_pos positive]
  · intro negative
    unfold signedPhysicalVolume physicalVolume absoluteJacobian
    rw [abs_of_neg negative]
    ring

/-- A physical covector pulls back to Aᵀg; translation does not enter. -/
def Chart.physicalGradient (chart : Chart) (sourceGradient : Vector2) : Vector2 :=
  chart.matrix.inverse.transpose.apply sourceGradient

theorem Chart.gradient_pullback (chart : Chart) (sourceGradient : Vector2) :
    chart.matrix.covectorApply (chart.physicalGradient sourceGradient) = sourceGradient := by
  rcases chart with ⟨⟨a, b, c, d⟩, translation, nonzero⟩
  rcases sourceGradient with ⟨gx, gy⟩
  simp only [Matrix2.covectorApply, physicalGradient, Matrix2.transpose, Matrix2.apply,
    Matrix2.inverse]
  apply Vector2.ext <;> simp only <;> field_simp [nonzero] <;> simp only [Matrix2.det] at * <;> ring

/-- If K is the chart diffusion matrix, Kₓ = A K Aᵀ / |det A|. -/
def Chart.physicalDiffusion (chart : Chart) (sourceDiffusion : Matrix2) : Matrix2 :=
  Matrix2.scale (1 / chart.absoluteJacobian)
    ((chart.matrix.mul sourceDiffusion).mul chart.matrix.transpose)

/-- The determinant factor and both covector transports cancel exactly in the
physical weak-form density.  This is the bounded affine algebraic content of
∫ₓ gₓᵀKₓhₓ dx = ∫ξ (Aᵀgₓ)ᵀK(Aᵀhₓ)dξ. -/
theorem Chart.diffusion_density (chart : Chart) (sourceDiffusion : Matrix2)
    (left right : Vector2) :
    chart.absoluteJacobian * (chart.physicalDiffusion sourceDiffusion).bilinear
      (chart.physicalGradient left) (chart.physicalGradient right) =
    sourceDiffusion.bilinear left right := by
  rcases chart with ⟨⟨a, b, c, d⟩, translation, nonzero⟩
  rcases sourceDiffusion with ⟨ka, kb, kc, kd⟩
  rcases left with ⟨lx, ly⟩
  rcases right with ⟨rx, ry⟩
  have determinant_nonzero : a * d - b * c ≠ 0 := nonzero
  have absolute_nonzero : |a * d - b * c| ≠ 0 := abs_ne_zero.mpr determinant_nonzero
  simp only [absoluteJacobian, physicalDiffusion, physicalGradient, Matrix2.bilinear,
    Matrix2.scale, Matrix2.mul, Matrix2.transpose, Matrix2.apply, Matrix2.inverse,
    Matrix2.det, Vector2.dot] at *
  field_simp [determinant_nonzero, absolute_nonzero]
  ring

/-- A source-indexed bounded declaration.  The three source identifiers are
retained as indices; their external empirical meaning is not asserted here. -/
structure Declaration where
  identifier : String
  domain : String
  physicalFrame : String
  measureSource : String
  gradientSource : String
  operatorSource : String
  sourceVolume : ℚ
  matrix : Matrix2
  translation : Vector2
  sourceGradient : Vector2
  sourceDiffusion : Matrix2
  jacobian_nonzero : matrix.det ≠ 0
  source_volume_nonnegative : 0 ≤ sourceVolume
  diffusion_symmetric : sourceDiffusion.transpose = sourceDiffusion
  deriving DecidableEq, Repr

def Declaration.chart (declaration : Declaration) : Chart :=
  ⟨declaration.matrix, declaration.translation, declaration.jacobian_nonzero⟩

theorem Declaration.change_of_variables (declaration : Declaration) :
    declaration.chart.physicalVolume declaration.sourceVolume =
        declaration.chart.absoluteJacobian * declaration.sourceVolume ∧
    declaration.chart.signedPhysicalVolume declaration.sourceVolume =
        declaration.matrix.det * declaration.sourceVolume ∧
    declaration.matrix.covectorApply
        (declaration.chart.physicalGradient declaration.sourceGradient) = declaration.sourceGradient ∧
    declaration.chart.absoluteJacobian *
        (declaration.chart.physicalDiffusion declaration.sourceDiffusion).bilinear
          (declaration.chart.physicalGradient declaration.sourceGradient)
          (declaration.chart.physicalGradient declaration.sourceGradient) =
      declaration.sourceDiffusion.bilinear declaration.sourceGradient declaration.sourceGradient := by
  exact ⟨rfl, rfl, declaration.chart.gradient_pullback _,
    declaration.chart.diffusion_density _ _ _⟩

theorem Declaration.orientation_sign (declaration : Declaration) :
    (0 < declaration.matrix.det → declaration.chart.signedPhysicalVolume declaration.sourceVolume =
      declaration.chart.physicalVolume declaration.sourceVolume) ∧
    (declaration.matrix.det < 0 → declaration.chart.signedPhysicalVolume declaration.sourceVolume =
      -declaration.chart.physicalVolume declaration.sourceVolume) :=
  declaration.chart.signed_volume_orientation _

/-- Bounded three-dimensional affine charts use the same coordinate-transport
semantics as `Chart`, with a distinct fixed-arity rational representation. -/
structure Vector3 where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq, Repr

structure Matrix3 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ
  g : ℚ
  h : ℚ
  i : ℚ
  deriving DecidableEq, Repr

@[ext] theorem Vector3.ext {left right : Vector3}
    (x : left.x = right.x) (y : left.y = right.y) (z : left.z = right.z) : left = right := by
  cases left
  cases right
  simp_all

@[ext] theorem Matrix3.ext {left right : Matrix3}
    (a : left.a = right.a) (b : left.b = right.b) (c : left.c = right.c)
    (d : left.d = right.d) (e : left.e = right.e) (f : left.f = right.f)
    (g : left.g = right.g) (h : left.h = right.h) (i : left.i = right.i) : left = right := by
  cases left
  cases right
  simp_all

def Matrix3.det (m : Matrix3) : ℚ :=
  m.a * (m.e * m.i - m.f * m.h) - m.b * (m.d * m.i - m.f * m.g) +
    m.c * (m.d * m.h - m.e * m.g)

def Matrix3.transpose (m : Matrix3) : Matrix3 := ⟨m.a, m.d, m.g, m.b, m.e, m.h, m.c, m.f, m.i⟩

def Matrix3.mul (left right : Matrix3) : Matrix3 where
  a := left.a * right.a + left.b * right.d + left.c * right.g
  b := left.a * right.b + left.b * right.e + left.c * right.h
  c := left.a * right.c + left.b * right.f + left.c * right.i
  d := left.d * right.a + left.e * right.d + left.f * right.g
  e := left.d * right.b + left.e * right.e + left.f * right.h
  f := left.d * right.c + left.e * right.f + left.f * right.i
  g := left.g * right.a + left.h * right.d + left.i * right.g
  h := left.g * right.b + left.h * right.e + left.i * right.h
  i := left.g * right.c + left.h * right.f + left.i * right.i

def Matrix3.scale (factor : ℚ) (m : Matrix3) : Matrix3 :=
  ⟨factor * m.a, factor * m.b, factor * m.c,
   factor * m.d, factor * m.e, factor * m.f,
   factor * m.g, factor * m.h, factor * m.i⟩

def Matrix3.identity : Matrix3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

def Matrix3.apply (m : Matrix3) (v : Vector3) : Vector3 :=
  ⟨m.a * v.x + m.b * v.y + m.c * v.z,
   m.d * v.x + m.e * v.y + m.f * v.z,
   m.g * v.x + m.h * v.y + m.i * v.z⟩

def Matrix3.covectorApply (m : Matrix3) (gradient : Vector3) : Vector3 :=
  m.transpose.apply gradient

def Vector3.sub (left right : Vector3) : Vector3 :=
  ⟨left.x - right.x, left.y - right.y, left.z - right.z⟩

def Vector3.dot (left right : Vector3) : ℚ :=
  left.x * right.x + left.y * right.y + left.z * right.z

def Matrix3.bilinear (m : Matrix3) (left right : Vector3) : ℚ := left.dot (m.apply right)

def Matrix3.inverse (m : Matrix3) : Matrix3 :=
  ⟨(m.e * m.i - m.f * m.h) / m.det, (m.c * m.h - m.b * m.i) / m.det,
   (m.b * m.f - m.c * m.e) / m.det,
   (m.f * m.g - m.d * m.i) / m.det, (m.a * m.i - m.c * m.g) / m.det,
   (m.c * m.d - m.a * m.f) / m.det,
   (m.d * m.h - m.e * m.g) / m.det, (m.b * m.g - m.a * m.h) / m.det,
   (m.a * m.e - m.b * m.d) / m.det⟩

theorem Matrix3.inverse_mul (m : Matrix3) (nonzero : m.det ≠ 0) :
    m.inverse.mul m = Matrix3.identity := by
  rcases m with ⟨a, b, c, d, e, f, g, h, i⟩
  simp only [inverse, mul, identity]
  apply Matrix3.ext <;> simp only <;> field_simp [nonzero] <;> simp only [det] at * <;> ring

theorem Matrix3.mul_inverse (m : Matrix3) (nonzero : m.det ≠ 0) :
    m.mul m.inverse = Matrix3.identity := by
  rcases m with ⟨a, b, c, d, e, f, g, h, i⟩
  simp only [inverse, mul, identity]
  apply Matrix3.ext <;> simp only <;> field_simp [nonzero] <;> simp only [det] at * <;> ring

structure Chart3 where
  matrix : Matrix3
  translation : Vector3
  jacobian_nonzero : matrix.det ≠ 0

/-- The forward map is x = A ξ + t. -/
def Chart3.map (chart : Chart3) (source : Vector3) : Vector3 where
  x := (chart.matrix.apply source).x + chart.translation.x
  y := (chart.matrix.apply source).y + chart.translation.y
  z := (chart.matrix.apply source).z + chart.translation.z

/-- Embed the three original rational coordinates into the real chart carrier. -/
def Vector3.realCoordinates (point : Vector3) : Fin 3 → ℝ :=
  ![(point.x : ℝ), (point.y : ℝ), (point.z : ℝ)]

def Chart3.realMatrix (chart : Chart3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(chart.matrix.a : ℝ), (chart.matrix.b : ℝ), (chart.matrix.c : ℝ);
     (chart.matrix.d : ℝ), (chart.matrix.e : ℝ), (chart.matrix.f : ℝ);
     (chart.matrix.g : ℝ), (chart.matrix.h : ℝ), (chart.matrix.i : ℝ)]

def Chart3.realMapFin (chart : Chart3) (point : Fin 3 → ℝ) : Fin 3 → ℝ :=
  chart.realMatrix.mulVec point + chart.translation.realCoordinates

theorem Chart3.realMapFin_rational (chart : Chart3) (point : Vector3) :
    chart.realMapFin point.realCoordinates = (chart.map point).realCoordinates := by
  funext index
  fin_cases index <;>
    simp [Chart3.realMapFin, Chart3.realMatrix, Chart3.map, Vector3.realCoordinates,
      Matrix3.apply] <;> ring

theorem Chart3.realMatrix_det (chart : Chart3) :
    chart.realMatrix.det = (chart.matrix.det : ℝ) := by
  simp [Chart3.realMatrix, Matrix.det_fin_three, Matrix3.det]
  ring

theorem Chart3.realMatrix_det_ne_zero (chart : Chart3) : chart.realMatrix.det ≠ 0 := by
  rw [chart.realMatrix_det]
  exact_mod_cast chart.jacobian_nonzero

theorem Chart3.continuous_realMapFin (chart : Chart3) : Continuous chart.realMapFin :=
  (LinearMap.continuous_on_pi chart.realMatrix.toLin').add continuous_const

/-- The actual three-axis Lebesgue pushforward uses the original affine determinant. -/
theorem Chart3.map_volume_fin (chart : Chart3) :
    Measure.map chart.realMapFin (volume : Measure (Fin 3 → ℝ)) =
      ENNReal.ofReal |(chart.matrix.det : ℝ)⁻¹| • volume := by
  simpa only [Chart3.realMapFin, chart.realMatrix_det] using
    map_affine_volume_fin chart.realMatrix chart.translation.realCoordinates chart.realMatrix_det_ne_zero

theorem Chart3.integral_realMapFin_volume (chart : Chart3) (field : (Fin 3 → ℝ) → ℝ)
    (integrable : Integrable field volume) :
    Integrable (fun point => field (chart.realMapFin point)) volume ∧
      (∫ point, field (chart.realMapFin point)) =
        |(chart.matrix.det : ℝ)⁻¹| * (∫ point, field point) :=
  integral_measure_pullback volume volume chart.realMapFin chart.continuous_realMapFin.measurable.aemeasurable
    _ chart.map_volume_fin field integrable

noncomputable def Chart3.realPhysicalCovector (chart : Chart3) (covector : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  (chart.realMatrix⁻¹).transpose.mulVec covector

theorem Chart3.real_covector_pullback (chart : Chart3) (covector : Fin 3 → ℝ) :
    chart.realMatrix.transpose.mulVec (chart.realPhysicalCovector covector) = covector :=
  inverse_transpose_cancels chart.realMatrix chart.realMatrix_det_ne_zero covector

def Chart3.realLinear (chart : Chart3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  matrixLinear chart.realMatrix

theorem Chart3.hasFDerivAt_realMapFin (chart : Chart3) (point : Fin 3 → ℝ) :
    HasFDerivAt chart.realMapFin chart.realLinear point :=
  chart.realLinear.hasFDerivAt.add_const chart.translation.realCoordinates

theorem Chart3.hasFDerivAt_covector_pullback (chart : Chart3) (point : Fin 3 → ℝ)
    (field : (Fin 3 → ℝ) → ℝ) (referenceCovector : Fin 3 → ℝ)
    (physicalDerivative : HasFDerivAt field
      (covectorForm (chart.realPhysicalCovector referenceCovector)) (chart.realMapFin point)) :
    HasFDerivAt (field ∘ chart.realMapFin) (covectorForm referenceCovector) point := by
  have derivative := physicalDerivative.comp point (chart.hasFDerivAt_realMapFin point)
  change HasFDerivAt _ ((covectorForm (chart.realPhysicalCovector referenceCovector)).comp
    (matrixLinear chart.realMatrix)) _ at derivative
  rwa [covectorForm_comp_matrix, chart.real_covector_pullback] at derivative

noncomputable def Chart3.realPhysicalDiffusion (chart : Chart3)
    (diffusion : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |(chart.matrix.det : ℝ)|⁻¹ • (chart.realMatrix * diffusion * chart.realMatrix.transpose)

theorem Chart3.real_diffusion_density (chart : Chart3)
    (diffusion : Matrix (Fin 3) (Fin 3) ℝ) (left right : Fin 3 → ℝ) :
    |(chart.matrix.det : ℝ)| *
        dotProduct (chart.realPhysicalCovector left)
          ((chart.realPhysicalDiffusion diffusion).mulVec (chart.realPhysicalCovector right)) =
      dotProduct left (diffusion.mulVec right) := by
  simpa only [Chart3.realPhysicalCovector, Chart3.realPhysicalDiffusion, chart.realMatrix_det] using
    real_diffusion_density_fin chart.realMatrix chart.realMatrix_det_ne_zero diffusion left right

theorem Chart3.integral_diffusion_density (chart : Chart3) (reference physical : DiffusionFields 3)
    (operator : ∀ point, physical.operator (chart.realMapFin point) =
      chart.realPhysicalDiffusion (reference.operator point))
    (left : ∀ point, physical.left (chart.realMapFin point) =
      chart.realPhysicalCovector (reference.left point))
    (right : ∀ point, physical.right (chart.realMapFin point) =
      chart.realPhysicalCovector (reference.right point))
    (integrable : Integrable physical.density volume) :
    Integrable reference.density volume ∧
      (∫ point, reference.density point) = ∫ point, physical.density point := by
  have determinant : (chart.matrix.det : ℝ) ≠ 0 := by
    rw [← chart.realMatrix_det]
    exact chart.realMatrix_det_ne_zero
  refine integral_normalized_density volume volume chart.realMapFin _ determinant reference physical
    (chart.integral_realMapFin_volume physical.density integrable) (Filter.Eventually.of_forall ?_)
  intro point
  simpa only [DiffusionFields.density, operator point, left point, right point] using
    (chart.real_diffusion_density (reference.operator point) (reference.left point) (reference.right point)).symm

noncomputable def Chart3.realInverseMapFin (chart : Chart3) (point : Fin 3 → ℝ) : Fin 3 → ℝ :=
  affineInverse chart.realMatrix chart.translation.realCoordinates point

theorem Chart3.realInverseMapFin_map (chart : Chart3) (point : Fin 3 → ℝ) :
    chart.realInverseMapFin (chart.realMapFin point) = point :=
  affineInverse_left chart.realMatrix chart.realMatrix_det_ne_zero chart.translation.realCoordinates point

theorem Chart3.realMapFin_inverse (chart : Chart3) (point : Fin 3 → ℝ) :
    chart.realMapFin (chart.realInverseMapFin point) = point :=
  affineInverse_right chart.realMatrix chart.realMatrix_det_ne_zero chart.translation.realCoordinates point

theorem Chart3.continuous_realInverseMapFin (chart : Chart3) : Continuous chart.realInverseMapFin :=
  continuous_affineInverse chart.realMatrix chart.translation.realCoordinates

noncomputable def Chart3.realHomeomorphism (chart : Chart3) : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun := chart.realMapFin
  invFun := chart.realInverseMapFin
  left_inv := chart.realInverseMapFin_map
  right_inv := chart.realMapFin_inverse
  continuous_toFun := chart.continuous_realMapFin
  continuous_invFun := chart.continuous_realInverseMapFin

theorem Chart3.map_restrict_volume_fin (chart : Chart3) (region : Set (Fin 3 → ℝ)) :
    Measure.map chart.realMapFin (volume.restrict region) =
      ENNReal.ofReal |(chart.matrix.det : ℝ)⁻¹| • volume.restrict (chart.realMapFin '' region) := by
  have mapped := map_restrict_homeomorphism chart.realHomeomorphism volume region
  change Measure.map chart.realMapFin (volume.restrict region) =
    (Measure.map chart.realMapFin volume).restrict (chart.realMapFin '' region) at mapped
  rw [mapped, chart.map_volume_fin, Measure.restrict_smul]

theorem Chart3.integral_realMapFin_restrict_volume (chart : Chart3) (region : Set (Fin 3 → ℝ))
    (field : (Fin 3 → ℝ) → ℝ)
    (integrable : IntegrableOn field (chart.realMapFin '' region)) :
    IntegrableOn (fun point => field (chart.realMapFin point)) region ∧
      (∫ point in region, field (chart.realMapFin point)) =
        |(chart.matrix.det : ℝ)⁻¹| * (∫ point in chart.realMapFin '' region, field point) :=
  integral_measure_pullback (volume.restrict region) (volume.restrict (chart.realMapFin '' region))
    chart.realMapFin chart.continuous_realMapFin.measurable.aemeasurable _ (chart.map_restrict_volume_fin region)
    field integrable

theorem Chart3.integral_diffusion_density_on (chart : Chart3) (region : Set (Fin 3 → ℝ))
    (measurable : MeasurableSet region) (reference physical : DiffusionFields 3)
    (operator : ∀ point ∈ region, physical.operator (chart.realMapFin point) =
      chart.realPhysicalDiffusion (reference.operator point))
    (left : ∀ point ∈ region, physical.left (chart.realMapFin point) =
      chart.realPhysicalCovector (reference.left point))
    (right : ∀ point ∈ region, physical.right (chart.realMapFin point) =
      chart.realPhysicalCovector (reference.right point))
    (integrable : IntegrableOn physical.density (chart.realMapFin '' region)) :
    IntegrableOn reference.density region ∧
      (∫ point in region, reference.density point) =
        ∫ point in chart.realMapFin '' region, physical.density point := by
  have determinant : (chart.matrix.det : ℝ) ≠ 0 := by
    rw [← chart.realMatrix_det]
    exact chart.realMatrix_det_ne_zero
  refine integral_normalized_density (volume.restrict region) (volume.restrict (chart.realMapFin '' region))
    chart.realMapFin _ determinant reference physical
    (chart.integral_realMapFin_restrict_volume region physical.density integrable) ?_
  filter_upwards [ae_restrict_mem measurable] with point member
  simpa only [DiffusionFields.density, operator point member, left point member, right point member] using
    (chart.real_diffusion_density (reference.operator point) (reference.left point) (reference.right point)).symm

def Chart3.inverseMap (chart : Chart3) (physical : Vector3) : Vector3 :=
  chart.matrix.inverse.apply (physical.sub chart.translation)

theorem Chart3.inverseMap_map (chart : Chart3) (source : Vector3) :
    chart.inverseMap (chart.map source) = source := by
  rcases chart with ⟨⟨a, b, c, d, e, f, g, h, i⟩, ⟨tx, ty, tz⟩, nonzero⟩
  rcases source with ⟨x, y, z⟩
  simp only [inverseMap, map, Matrix3.apply, Vector3.sub, Matrix3.inverse]
  apply Vector3.ext <;> simp only <;> field_simp [nonzero] <;> simp only [Matrix3.det] at * <;> ring

def Chart3.absoluteJacobian (chart : Chart3) : ℚ := |chart.matrix.det|

theorem Chart3.absoluteJacobian_nonzero (chart : Chart3) : chart.absoluteJacobian ≠ 0 := by
  exact abs_ne_zero.mpr chart.jacobian_nonzero

def Chart3.physicalVolume (chart : Chart3) (sourceVolume : ℚ) : ℚ :=
  chart.absoluteJacobian * sourceVolume

def Chart3.signedPhysicalVolume (chart : Chart3) (sourceVolume : ℚ) : ℚ :=
  chart.matrix.det * sourceVolume

theorem Chart3.physicalVolume_eq (chart : Chart3) (sourceVolume : ℚ) :
    chart.physicalVolume sourceVolume = chart.absoluteJacobian * sourceVolume := rfl

theorem Chart3.signedPhysicalVolume_eq (chart : Chart3) (sourceVolume : ℚ) :
    chart.signedPhysicalVolume sourceVolume = chart.matrix.det * sourceVolume := rfl

theorem Chart3.signed_volume_orientation (chart : Chart3) (sourceVolume : ℚ) :
    (0 < chart.matrix.det → chart.signedPhysicalVolume sourceVolume = chart.physicalVolume sourceVolume) ∧
    (chart.matrix.det < 0 → chart.signedPhysicalVolume sourceVolume = -chart.physicalVolume sourceVolume) := by
  constructor
  · intro positive
    unfold signedPhysicalVolume physicalVolume absoluteJacobian
    rw [abs_of_pos positive]
  · intro negative
    unfold signedPhysicalVolume physicalVolume absoluteJacobian
    rw [abs_of_neg negative]
    ring

/-- A physical covector pulls back to Aᵀg; translation does not enter. -/
def Chart3.physicalGradient (chart : Chart3) (sourceGradient : Vector3) : Vector3 :=
  chart.matrix.inverse.transpose.apply sourceGradient

theorem Chart3.gradient_pullback (chart : Chart3) (sourceGradient : Vector3) :
    chart.matrix.covectorApply (chart.physicalGradient sourceGradient) = sourceGradient := by
  rcases chart with ⟨⟨a, b, c, d, e, f, g, h, i⟩, translation, nonzero⟩
  rcases sourceGradient with ⟨gx, gy, gz⟩
  simp only [Matrix3.covectorApply, physicalGradient, Matrix3.transpose, Matrix3.apply,
    Matrix3.inverse]
  apply Vector3.ext <;> simp only <;> field_simp [nonzero] <;> simp only [Matrix3.det] at * <;> ring

/-- If K is the chart diffusion matrix, Kₓ = A K Aᵀ / |det A|. -/
def Chart3.physicalDiffusion (chart : Chart3) (sourceDiffusion : Matrix3) : Matrix3 :=
  Matrix3.scale (1 / chart.absoluteJacobian)
    ((chart.matrix.mul sourceDiffusion).mul chart.matrix.transpose)

theorem Matrix3.bilinear_scale (factor : ℚ) (m : Matrix3) (left right : Vector3) :
    (Matrix3.scale factor m).bilinear left right = factor * m.bilinear left right := by
  rcases m with ⟨a, b, c, d, e, f, g, h, i⟩
  rcases left with ⟨lx, ly, lz⟩
  rcases right with ⟨rx, ry, rz⟩
  simp only [scale, bilinear, apply, Vector3.dot]
  ring

theorem Matrix3.bilinear_mul_transpose (a d : Matrix3) (left right : Vector3) :
    ((a.mul d).mul a.transpose).bilinear left right =
      d.bilinear (a.transpose.apply left) (a.transpose.apply right) := by
  rcases a with ⟨aa, ab, ac, ad, ae, af, ag, ah, ai⟩
  rcases d with ⟨da, db, dc, dd, de, df, dg, dh, di⟩
  rcases left with ⟨lx, ly, lz⟩
  rcases right with ⟨rx, ry, rz⟩
  simp only [bilinear, mul, transpose, apply, Vector3.dot]
  ring

/-- The determinant factor and both covector transports cancel exactly in the
physical weak-form density. -/
theorem Chart3.diffusion_density (chart : Chart3) (sourceDiffusion : Matrix3)
    (left right : Vector3) :
    chart.absoluteJacobian * (chart.physicalDiffusion sourceDiffusion).bilinear
      (chart.physicalGradient left) (chart.physicalGradient right) =
    sourceDiffusion.bilinear left right := by
  simp only [physicalDiffusion, Matrix3.bilinear_scale]
  rw [Matrix3.bilinear_mul_transpose]
  change chart.absoluteJacobian * (1 / chart.absoluteJacobian *
    sourceDiffusion.bilinear
      (chart.matrix.covectorApply (chart.physicalGradient left))
      (chart.matrix.covectorApply (chart.physicalGradient right))) = _
  rw [chart.gradient_pullback, chart.gradient_pullback]
  field_simp [chart.absoluteJacobian_nonzero]

/-- A source-indexed bounded 3D declaration. -/
structure Declaration3 where
  identifier : String
  domain : String
  physicalFrame : String
  measureSource : String
  gradientSource : String
  operatorSource : String
  sourceVolume : ℚ
  matrix : Matrix3
  translation : Vector3
  sourceGradient : Vector3
  sourceDiffusion : Matrix3
  jacobian_nonzero : matrix.det ≠ 0
  source_volume_nonnegative : 0 ≤ sourceVolume
  diffusion_symmetric : sourceDiffusion.transpose = sourceDiffusion
  deriving DecidableEq, Repr

def Declaration3.chart (declaration : Declaration3) : Chart3 :=
  ⟨declaration.matrix, declaration.translation, declaration.jacobian_nonzero⟩

theorem Declaration3.change_of_variables (declaration : Declaration3) :
    declaration.chart.physicalVolume declaration.sourceVolume =
        declaration.chart.absoluteJacobian * declaration.sourceVolume ∧
    declaration.chart.signedPhysicalVolume declaration.sourceVolume =
        declaration.matrix.det * declaration.sourceVolume ∧
    declaration.matrix.covectorApply
        (declaration.chart.physicalGradient declaration.sourceGradient) = declaration.sourceGradient ∧
    declaration.chart.absoluteJacobian *
        (declaration.chart.physicalDiffusion declaration.sourceDiffusion).bilinear
          (declaration.chart.physicalGradient declaration.sourceGradient)
          (declaration.chart.physicalGradient declaration.sourceGradient) =
      declaration.sourceDiffusion.bilinear declaration.sourceGradient declaration.sourceGradient := by
  exact ⟨rfl, rfl, declaration.chart.gradient_pullback _,
    declaration.chart.diffusion_density _ _ _⟩

theorem Declaration3.orientation_sign (declaration : Declaration3) :
    (0 < declaration.matrix.det → declaration.chart.signedPhysicalVolume declaration.sourceVolume =
      declaration.chart.physicalVolume declaration.sourceVolume) ∧
    (declaration.matrix.det < 0 → declaration.chart.signedPhysicalVolume declaration.sourceVolume =
      -declaration.chart.physicalVolume declaration.sourceVolume) :=
  declaration.chart.signed_volume_orientation _

#print axioms Matrix2.inverse_mul
#print axioms Matrix2.mul_inverse
#print axioms Chart.realMap_rational
#print axioms Chart.continuous_realMap
#print axioms Chart.pushforward_apply
#print axioms Chart.pushforward_null_iff
#print axioms Chart.integrable_pullback
#print axioms Chart.integral_pushforward
#print axioms Chart.realMapFin_pair
#print axioms Chart.realMatrix_det
#print axioms Chart.realMatrix_det_ne_zero
#print axioms Chart.continuous_realMapFin
#print axioms Chart.map_volume_fin
#print axioms Chart.integral_realMapFin_volume
#print axioms Chart.real_covector_pullback
#print axioms Chart.hasFDerivAt_realMapFin
#print axioms Chart.hasFDerivAt_pullback
#print axioms Chart.covectorForm_comp
#print axioms Chart.hasFDerivAt_covector_pullback
#print axioms Chart.real_diffusion_density
#print axioms Chart.integral_diffusion_density
#print axioms Chart.realInverseMapFin_map
#print axioms Chart.realMapFin_inverse
#print axioms Chart.continuous_realInverseMapFin
#print axioms Chart.map_restrict_volume_fin
#print axioms Chart.integral_realMapFin_restrict_volume
#print axioms Chart.integral_diffusion_density_on
#print axioms Chart.inverseMap_map
#print axioms Chart.signed_volume_orientation
#print axioms Chart.gradient_pullback
#print axioms Chart.diffusion_density
#print axioms Declaration.change_of_variables
#print axioms Declaration.orientation_sign
#print axioms Matrix3.inverse_mul
#print axioms Matrix3.mul_inverse
#print axioms Chart3.realMapFin_rational
#print axioms Chart3.realMatrix_det
#print axioms Chart3.realMatrix_det_ne_zero
#print axioms Chart3.continuous_realMapFin
#print axioms Chart3.map_volume_fin
#print axioms Chart3.integral_realMapFin_volume
#print axioms Chart3.real_covector_pullback
#print axioms Chart3.hasFDerivAt_realMapFin
#print axioms Chart3.hasFDerivAt_covector_pullback
#print axioms Chart3.real_diffusion_density
#print axioms Chart3.integral_diffusion_density
#print axioms Chart3.realInverseMapFin_map
#print axioms Chart3.realMapFin_inverse
#print axioms Chart3.continuous_realInverseMapFin
#print axioms Chart3.map_restrict_volume_fin
#print axioms Chart3.integral_realMapFin_restrict_volume
#print axioms Chart3.integral_diffusion_density_on
#print axioms Chart3.inverseMap_map
#print axioms Chart3.signed_volume_orientation
#print axioms Chart3.gradient_pullback
#print axioms Chart3.diffusion_density
#print axioms Declaration3.change_of_variables
#print axioms Declaration3.orientation_sign

end GeoLean.General.PhysicalChart
