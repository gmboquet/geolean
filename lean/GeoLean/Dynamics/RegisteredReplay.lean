import GeoLean.Wire.Fields

/-! Common admission for the registered finite dynamics replays. -/
namespace GeoLean.Dynamics.RegisteredReplay

open GeoLean.Wire

abbrev Bytes := List UInt8

/-- Counts of the original data and the admitted mathematical work. -/
structure Workload where
  bytes : Nat
  stages : Nat
  updates : Nat
  observations : Nat
  seriesTerms : Nat
  deriving DecidableEq, Repr

structure Budget where
  wire : Limits
  maximum : Workload

def inputBytes (documents : List Bytes) : Nat :=
  (documents.map List.length).sum

def Budget.acceptsBytes (budget : Budget) (documents : List Bytes) : Bool :=
  decide (inputBytes documents ≤ budget.maximum.bytes)

theorem Budget.acceptsBytes_exact (budget : Budget) (documents : List Bytes) :
    budget.acceptsBytes documents = true ↔ inputBytes documents ≤ budget.maximum.bytes := by
  simp [Budget.acceptsBytes]

def Workload.Fits (work : Workload) (budget : Budget) : Prop :=
  work.bytes ≤ budget.maximum.bytes ∧ work.stages ≤ budget.maximum.stages ∧
    work.updates ≤ budget.maximum.updates ∧ work.observations ≤ budget.maximum.observations ∧
    work.seriesTerms ≤ budget.maximum.seriesTerms

instance (work : Workload) (budget : Budget) : Decidable (work.Fits budget) := by
  unfold Workload.Fits
  infer_instance

structure AdmittedWork (budget : Budget) (work : Workload) : Type where
  within_bounds : work.Fits budget

def Budget.admit (budget : Budget) (work : Workload) : Option (AdmittedWork budget work) :=
  if within : work.Fits budget then some ⟨within⟩ else none

theorem Budget.admit_exact (budget : Budget) (work : Workload) :
    (budget.admit work).isSome = true ↔ work.Fits budget := by
  by_cases within : work.Fits budget <;> simp [Budget.admit, within]

#print axioms Budget.acceptsBytes_exact
#print axioms Budget.admit_exact

end GeoLean.Dynamics.RegisteredReplay
