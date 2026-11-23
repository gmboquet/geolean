import GeoLean.UQ.PartitionedDualBound

/-! Feasible weighted support witnesses for the same continuous moment class. -/
namespace GeoLean.UQ.PartitionedDualWitness

open GeoLean.General (SourceIndex)
open GeoLean.UQ.RobustSource (affineReal evalAffine)
open GeoLean.UQ.PartitionedDualDomain
open GeoLean.UQ.PartitionedDualBound
open MeasureTheory Set
open scoped ENNReal

structure Atom where
  original : SourceIndex
  point : ℚ
  weight : ℚ
  cell : SourceIndex
  value : ℚ
  deriving DecidableEq

def Atom.Valid (atom : Atom) (profile : Profile) : Prop :=
  0 ≤ atom.weight ∧ profile.partition.domain.lower ≤ atom.point ∧ atom.point ≤ profile.partition.domain.upper ∧
    (rationalCell profile.partition atom.point).map
        (fun cell => (cell.original, cell.objective.eval atom.point)) = some (atom.cell, atom.value)

instance (atom : Atom) (profile : Profile) : Decidable (atom.Valid profile) := by
  unfold Atom.Valid
  infer_instance

structure Witness where
  atoms : List Atom
  feasible : ℚ
  gap : ℚ
  deriving DecidableEq

def Witness.Valid (witness : Witness) (profile : Profile) : Prop :=
  (witness.atoms.map (fun atom => atom.original.digest)).Nodup ∧
    (∀ atom ∈ witness.atoms, atom.Valid profile) ∧
    (witness.atoms.map Atom.weight).sum = 1 ∧
    (witness.atoms.map (fun atom => atom.weight * evalAffine profile.moment atom.point)).sum = profile.target ∧
    (witness.atoms.map (fun atom => atom.weight * atom.value)).sum = witness.feasible ∧
    0 ≤ witness.gap ∧ witness.gap = profile.dualUpper - witness.feasible

instance (witness : Witness) (profile : Profile) : Decidable (witness.Valid profile) := by
  unfold Witness.Valid
  infer_instance

private def Atom.coordinate {atom : Atom} {profile : Profile} (valid : atom.Valid profile) :
    Parameters profile.partition :=
  ⟨(atom.point : ℝ), by exact_mod_cast valid.2.1, by exact_mod_cast valid.2.2.1⟩

theorem Atom.objective_exact {atom : Atom} {profile : Profile} (valid : atom.Valid profile) :
    objective profile.partition (atom.coordinate valid) = (atom.value : ℝ) := by
  obtain ⟨cell, selected, agreement⟩ := Option.map_eq_some_iff.mp valid.2.2.2
  have objectiveValue := congrArg Prod.snd agreement
  exact (objective_at_rational (atom.coordinate valid).property selected).trans
    (congrArg (fun q : ℚ => (q : ℝ)) objectiveValue)

private noncomputable def mixture {X : Type*} [MeasurableSpace X] : List (ℚ × X) → Measure X
  | [] => 0
  | (weight, point) :: rest => ENNReal.ofReal (weight : ℝ) • Measure.dirac point + mixture rest

private theorem cast_list_sum (values : List ℚ) :
    (values.sum : ℝ) = (values.map (fun value : ℚ => (value : ℝ))).sum := by
  induction values with
  | nil => simp
  | cons head tail ih => simp [Rat.cast_add, ih]

private theorem mixture_total {X : Type*} [MeasurableSpace X] (atoms : List (ℚ × X))
    (nonnegative : ∀ atom ∈ atoms, 0 ≤ atom.1) :
    mixture atoms univ = ENNReal.ofReal (((atoms.map Prod.fst).sum : ℚ) : ℝ) := by
  induction atoms with
  | nil => simp [mixture]
  | cons atom rest ih =>
    rcases atom with ⟨weight, point⟩
    have positive : (0 : ℝ) ≤ weight := by exact_mod_cast nonnegative _ List.mem_cons_self
    have tail : ∀ atom ∈ rest, 0 ≤ atom.1 := fun atom member => nonnegative atom (List.mem_cons_of_mem _ member)
    have tailPositive : (0 : ℝ) ≤ ((rest.map Prod.fst).sum : ℚ) := by
      exact_mod_cast (List.sum_nonneg fun amount member => by
        obtain ⟨retained, present, rfl⟩ := List.mem_map.mp member
        exact tail retained present)
    rw [mixture, Measure.add_apply _ _ univ, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, ih tail, List.map_cons, List.sum_cons, Rat.cast_add, ENNReal.ofReal_add positive tailPositive]

private theorem mixture_integral {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (atoms : List (ℚ × X)) (nonnegative : ∀ atom ∈ atoms, 0 ≤ atom.1) (f : X → ℝ) :
    Integrable f (mixture atoms) ∧
      (∫ x, f x ∂mixture atoms) = (atoms.map (fun atom => (atom.1 : ℝ) * f atom.2)).sum := by
  induction atoms with
  | nil => simp [mixture]
  | cons atom rest ih =>
    rcases atom with ⟨weight, point⟩
    have positive : (0 : ℝ) ≤ weight := by exact_mod_cast nonnegative _ List.mem_cons_self
    obtain ⟨integrableTail, exactTail⟩ := ih (fun item retained => nonnegative item (List.mem_cons_of_mem _ retained))
    have atPoint : Integrable f (Measure.dirac point) := by
      apply integrable_dirac
      simp
    have weighted := atPoint.smul_measure (c := ENNReal.ofReal (weight : ℝ)) ENNReal.ofReal_ne_top
    refine ⟨weighted.add_measure integrableTail, ?_⟩
    rw [mixture, integral_add_measure weighted integrableTail, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal positive, smul_eq_mul, exactTail]
    rfl

private def Witness.support {witness : Witness} {profile : Profile} (valid : witness.Valid profile) :
    List (ℚ × Parameters profile.partition) :=
  witness.atoms.attach.map (fun atom => (atom.val.weight, atom.val.coordinate (valid.2.1 atom.val atom.property)))

private theorem Witness.support_nonnegative {witness : Witness} {profile : Profile} (valid : witness.Valid profile) :
    ∀ atom ∈ witness.support valid, 0 ≤ atom.1 := by
  intro weight kept
  obtain ⟨atom, _, rfl⟩ := List.mem_map.mp kept
  exact (valid.2.1 atom.val atom.property).1

private theorem Witness.support_weight_total {witness : Witness} {profile : Profile} (valid : witness.Valid profile) :
    ((witness.support valid).map Prod.fst).sum = 1 := by
  unfold Witness.support
  rw [List.map_map]
  change (witness.atoms.attach.map fun atom => atom.val.weight).sum = 1
  rw [List.attach_map_val]
  exact valid.2.2.1

private theorem Witness.support_integral {witness : Witness} {profile : Profile} (valid : witness.Valid profile)
    (f : Parameters profile.partition → ℝ) (value : Atom → ℚ)
    (corresponds : ∀ atom (retained : atom ∈ witness.atoms),
      f (atom.coordinate (valid.2.1 atom retained)) = (value atom : ℝ)) :
    Integrable f (mixture (witness.support valid)) ∧
      (∫ point, f point ∂mixture (witness.support valid)) =
        ((witness.atoms.map fun atom => atom.weight * value atom).sum : ℚ) := by
  obtain ⟨checked, exact⟩ := mixture_integral (witness.support valid) (witness.support_nonnegative valid) f
  refine ⟨checked, exact.trans ?_⟩
  rw [Witness.support, List.map_map]
  change (witness.atoms.attach.map fun row =>
      (row.val.weight : ℝ) * f (row.val.coordinate (valid.2.1 row.val row.property))).sum =
    (((witness.atoms.map fun atom => atom.weight * value atom).sum : ℚ) : ℝ)
  calc
    _ = (witness.atoms.attach.map (fun row => ((row.val.weight * value row.val : ℚ) : ℝ))).sum := by
      congr 1
      apply List.map_congr_left
      intro row _
      rw [Rat.cast_mul, corresponds row.val row.property]
    _ = _ := by
      rw [List.attach_map_val (l := witness.atoms) (f := fun atom => ((atom.weight * value atom : ℚ) : ℝ)),
        cast_list_sum, List.map_map]
      rfl

def Attained (profile : Profile) (value : ℚ) : Prop :=
  ∃ law : Measure (Parameters profile.partition), IsProbabilityMeasure law ∧
    Integrable (objective profile.partition) law ∧
    Integrable (fun point => affineReal profile.moment point.val) law ∧
    (∫ point, affineReal profile.moment point.val ∂law) = (profile.target : ℝ) ∧
    (∫ point, objective profile.partition point ∂law) = (value : ℝ)

theorem Witness.attains_feasible_value {witness : Witness} {profile : Profile} (valid : witness.Valid profile) :
    Attained profile witness.feasible := by
  let law := mixture (witness.support valid)
  have probability : IsProbabilityMeasure law := by
    refine ⟨?_⟩
    change mixture (witness.support valid) univ = 1
    rw [mixture_total _ (witness.support_nonnegative valid), witness.support_weight_total valid]
    norm_num
  have moment := witness.support_integral valid (fun point => affineReal profile.moment point.val)
    (fun atom => evalAffine profile.moment atom.point) (by
      intro atom retained
      change affineReal profile.moment (atom.point : ℝ) = _
      unfold affineReal evalAffine
      push_cast
      rfl)
  have reached := witness.support_integral valid (objective profile.partition) Atom.value
    (fun atom retained => Atom.objective_exact (valid.2.1 atom retained))
  refine ⟨law, probability, reached.1, moment.1, ?_, ?_⟩
  · rw [moment.2, valid.2.2.2.1]
  · rw [reached.2, valid.2.2.2.2.1]

theorem Witness.zero_gap_is_attained_optimum {witness : Witness} {profile : Profile}
    (valid : witness.Valid profile) (dual : profile.Valid) (zero : witness.gap = 0) :
    Attained profile witness.feasible ∧ profile.GlobalUpper (witness.feasible : ℝ) := by
  have same : profile.dualUpper = witness.feasible :=
    sub_eq_zero.mp (valid.2.2.2.2.2.2.symm.trans zero)
  exact ⟨Witness.attains_feasible_value valid, same ▸ Profile.global_upper dual⟩

#print axioms Atom.objective_exact
#print axioms Witness.attains_feasible_value
#print axioms Witness.zero_gap_is_attained_optimum

end GeoLean.UQ.PartitionedDualWitness
