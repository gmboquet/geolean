import GeoLean.UQ.PartitionedDualDomain

/-! One affine dual majorant over every cell of a continuous domain. -/
namespace GeoLean.UQ.PartitionedDualBound

open GeoLean.UQ.ForwardSource (Affine)
open GeoLean.UQ.RobustSource (Quadratic quadraticReal affineReal)
open GeoLean.UQ.PartitionedDualDomain
open MeasureTheory Set

def rationalCell (partition : Partition) (point : ℚ) : Option Cell :=
  partition.cells.find? (fun cell => decide (cell.interval.lower ≤ point ∧ point ≤ cell.interval.upper))

noncomputable def realCell (partition : Partition) (point : ℝ) : Option Cell :=
  partition.cells.find? (fun cell =>
    decide ((cell.interval.lower : ℝ) ≤ point ∧ point ≤ (cell.interval.upper : ℝ)))

theorem realCell_at_rational (partition : Partition) (point : ℚ) :
    realCell partition (point : ℝ) = rationalCell partition point := by
  unfold realCell rationalCell
  congr 1
  funext cell
  have exact : ((cell.interval.lower : ℝ) ≤ (point : ℝ) ∧ (point : ℝ) ≤ (cell.interval.upper : ℝ)) ↔
      cell.interval.lower ≤ point ∧ point ≤ cell.interval.upper := by
    norm_cast
  by_cases admitted : cell.interval.lower ≤ point ∧ point ≤ cell.interval.upper
  · simp [admitted, exact.mpr admitted]
  · simp [admitted]

theorem realCell_valid {partition : Partition} {point : ℝ} {cell : Cell}
    (selected : realCell partition point = some cell) :
    cell ∈ partition.cells ∧ point ∈ cell.region := by
  unfold realCell at selected
  have included : decide ((cell.interval.lower : ℝ) ≤ point ∧ point ≤ (cell.interval.upper : ℝ)) = true :=
    List.find?_some (p := fun (piece : Cell) =>
      decide ((piece.interval.lower : ℝ) ≤ point ∧ point ≤ (piece.interval.upper : ℝ))) selected
  have inside : (cell.interval.lower : ℝ) ≤ point ∧ point ≤ (cell.interval.upper : ℝ) :=
    of_decide_eq_true included
  exact ⟨List.mem_of_find?_eq_some selected, inside⟩

theorem realCell_exists {partition : Partition} (valid : partition.Valid) (point : Parameters partition) :
    ∃ cell, realCell partition point.val = some cell := by
  obtain ⟨cover, retained, inside⟩ := Partition.retains_each_real_point valid point
  cases exact : realCell partition point.val with
  | some cell => exact ⟨cell, rfl⟩
  | none =>
    unfold realCell at exact
    exact False.elim ((List.find?_eq_none.mp exact cover retained) (decide_eq_true
      (show (cover.interval.lower : ℝ) ≤ point.val ∧ point.val ≤ (cover.interval.upper : ℝ) from inside)))

noncomputable def objective (partition : Partition) (point : Parameters partition) : ℝ :=
  ((realCell partition point.val).map (fun cell => quadraticReal cell.objective point.val)).getD 0

theorem objective_at_rational {partition : Partition} {point : ℚ} {cell : Cell}
    (inside : (point : ℝ) ∈ Icc (partition.domain.lower : ℝ) (partition.domain.upper : ℝ))
    (selected : rationalCell partition point = some cell) :
    objective partition ⟨(point : ℝ), inside⟩ = (cell.objective.eval point : ℝ) := by
  simp only [objective, realCell_at_rational, selected, Option.map_some, Option.getD_some]
  unfold quadraticReal Quadratic.eval
  push_cast
  rfl

def residual (cell : Cell) (moment dual : Affine) : Quadratic :=
  ⟨dual.intercept + dual.slope * moment.intercept - cell.objective.constant,
    dual.slope * moment.slope - cell.objective.linear, -cell.objective.quadratic⟩

theorem cell_majorant {cell : Cell} {moment dual : Affine}
    (ordered : cell.interval.lower ≤ cell.interval.upper)
    (checked : (residual cell moment dual).NonnegativeOn cell.interval.lower cell.interval.upper)
    {point : ℝ} (inside : point ∈ cell.region) :
    quadraticReal cell.objective point ≤ (dual.intercept : ℝ) + (dual.slope : ℝ) * affineReal moment point := by
  have nonnegative := Quadratic.nonnegative_on_real ordered checked inside
  unfold residual quadraticReal at nonnegative
  unfold quadraticReal affineReal
  push_cast at nonnegative
  nlinarith only [nonnegative]

structure Profile where
  partition : Partition
  moment : Affine
  target : ℚ
  dual : Affine
  numericalRadius : ℚ
  deriving DecidableEq

def Profile.dualUpper (profile : Profile) : ℚ :=
  profile.dual.intercept + profile.dual.slope * profile.target

def Profile.reportedUpper (profile : Profile) : ℚ :=
  profile.dualUpper + profile.numericalRadius

def Profile.Valid (profile : Profile) : Prop :=
  profile.partition.Valid ∧ 0 ≤ profile.numericalRadius ∧
    ∀ cell ∈ profile.partition.cells, cell.interval.lower ≤ cell.interval.upper ∧
      (residual cell profile.moment profile.dual).NonnegativeOn cell.interval.lower cell.interval.upper

instance (profile : Profile) : Decidable profile.Valid := by
  unfold Profile.Valid
  infer_instance

theorem Profile.pointwise_majorant {profile : Profile} (valid : profile.Valid) (point : Parameters profile.partition) :
    objective profile.partition point ≤ (profile.dual.intercept : ℝ) +
      (profile.dual.slope : ℝ) * affineReal profile.moment point.val := by
  obtain ⟨cell, selected⟩ := realCell_exists valid.1 point
  obtain ⟨retained, inside⟩ := realCell_valid selected
  obtain ⟨ordered, checked⟩ := valid.2.2 cell retained
  simpa only [objective, selected, Option.map_some, Option.getD_some] using cell_majorant ordered checked inside

def Profile.GlobalUpper (profile : Profile) (upper : ℝ) : Prop :=
  ∀ (law : Measure (Parameters profile.partition)) [IsProbabilityMeasure law],
    Integrable (objective profile.partition) law →
    Integrable (fun x => affineReal profile.moment x.val) law →
    (∫ x, affineReal profile.moment x.val ∂law) = (profile.target : ℝ) →
    (∫ x, objective profile.partition x ∂law) ≤ upper

theorem Profile.global_upper {profile : Profile} (valid : profile.Valid) :
    profile.GlobalUpper (profile.dualUpper : ℝ) := by
  intro law probability objectiveIntegrable momentIntegrable fixed
  have bound := GeoLean.UQ.global_affine_dual_upper law (objective profile.partition)
    (fun point => affineReal profile.moment point.val) (profile.target : ℝ)
    (profile.dual.intercept : ℝ) (profile.dual.slope : ℝ)
    objectiveIntegrable momentIntegrable fixed (Profile.pointwise_majorant valid)
  simpa only [Profile.dualUpper, Rat.cast_add, Rat.cast_mul] using bound

theorem Profile.expanded_upper {profile : Profile} (valid : profile.Valid) :
    profile.GlobalUpper (profile.reportedUpper : ℝ) := by
  intro law probability objectiveIntegrable momentIntegrable fixed
  have radius : (0 : ℝ) ≤ profile.numericalRadius := by exact_mod_cast valid.2.1
  have bound := Profile.global_upper valid law objectiveIntegrable momentIntegrable fixed
  exact bound.trans (by simpa only [Profile.reportedUpper, Rat.cast_add] using le_add_of_nonneg_right radius)

#print axioms realCell_at_rational
#print axioms realCell_exists
#print axioms objective_at_rational
#print axioms cell_majorant
#print axioms Profile.pointwise_majorant
#print axioms Profile.global_upper
#print axioms Profile.expanded_upper

end GeoLean.UQ.PartitionedDualBound
