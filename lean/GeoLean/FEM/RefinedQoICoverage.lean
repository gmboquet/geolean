import GeoLean.FEM.RefinementConvergence
import GeoLean.General.ScientificTypes

namespace GeoLean.FEM.RefinedQoICoverage
open GeoLean.General
open scoped BigOperators

structure ErrorRadii where
  adjacent : List ℚ
  terminal : ℚ
  solver : ℚ
  statistical : ℚ
  deriving DecidableEq

structure Selection where
  scientificContext : SourceIndex
  quantity : SourceIndex
  meshLevels : List SourceIndex
  law : SourceIndex
  procedure : SourceIndex
  radii : ErrorRadii
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  selected.meshLevels.length = selected.radii.adjacent.length + 1 ∧
  (∀ radius ∈ selected.radii.adjacent, 0 ≤ radius) ∧
    0 ≤ selected.radii.terminal ∧ 0 ≤ selected.radii.solver ∧ 0 ≤ selected.radii.statistical

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

def ErrorRadii.step (radii : ErrorRadii) (index : Nat) : ℚ :=
  radii.adjacent[index]?.getD 0

def ErrorRadii.numerical (radii : ErrorRadii) : ℚ :=
  radii.terminal + (∑ i ∈ Finset.range radii.adjacent.length, radii.step i) + radii.solver

def ErrorRadii.total (radii : ErrorRadii) : ℚ :=
  radii.numerical + radii.statistical

structure CheckedSelection (selected submitted : Selection) : Type where
  original : submitted = selected
  valid : selected.Valid

def CheckedSelection.check (selected submitted : Selection) : Option (CheckedSelection selected submitted) :=
  if exact : submitted = selected ∧ selected.Valid then some ⟨exact.1, exact.2⟩ else none

theorem CheckedSelection.check_accepts {selected submitted} :
    (check selected submitted).isSome = true ↔ submitted = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

theorem CheckedSelection.mesh_has_every_step {selected submitted} (checked : CheckedSelection selected submitted)
    {index : Nat} (step : index < selected.radii.adjacent.length) :
    index < selected.meshLevels.length ∧ index + 1 < selected.meshLevels.length := by
  rw [checked.valid.1]
  omega

#print axioms CheckedSelection.check_accepts
#print axioms CheckedSelection.mesh_has_every_step

end GeoLean.FEM.RefinedQoICoverage
