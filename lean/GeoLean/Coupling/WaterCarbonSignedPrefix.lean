import GeoLean.Coupling.WaterCarbonSlabWeights

/-! Signed nominal conservation with a local active roster on each slab.
The weights here are area-time measures, so multiplication by donor density
gives volume directly. The physical support and rates enter as premises. -/
namespace GeoLean.Coupling.WaterCarbonSignedPrefix

open GeoLean.Coupling.WaterCarbonSlabWeights (Areas)
open GeoLean.FEM.ConservativeCellTransfer (Balanced)
open scoped BigOperators

structure Slab where
  areaTime : Areas
  density : Fin areaTime.donors.length → ℚ

def Slab.Valid (slab : Slab) : Prop :=
  slab.areaTime.enrolled ∧ Balanced slab.areaTime.weights

instance (slab : Slab) : Decidable slab.Valid := by
  unfold Slab.Valid
  infer_instance

def Slab.donorAmount (slab : Slab) : ℚ :=
  ∑ donor, slab.areaTime.weights.sourceVolume donor * slab.density donor

def Slab.receivedAmount (slab : Slab) (receiver : Fin slab.areaTime.receivers.length) : ℚ :=
  ∑ donor, slab.areaTime.weights.overlap receiver donor * slab.density donor

def Slab.mappedAmount (slab : Slab) : ℚ :=
  ∑ receiver, slab.receivedAmount receiver

theorem Slab.conserves_signed (slab : Slab) (valid : slab.Valid) :
    slab.mappedAmount = slab.donorAmount := by
  unfold Slab.mappedAmount Slab.receivedAmount Slab.donorAmount
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, valid.2.source_partition]

structure Checked (slabs : List Slab) : Type where
  valid : ∀ slab ∈ slabs, slab.Valid

def check (slabs : List Slab) : Option (Checked slabs) :=
  if h : ∀ slab ∈ slabs, slab.Valid then some ⟨h⟩ else none

theorem check_accepts (slabs : List Slab) :
    (check slabs).isSome = true ↔ ∀ slab ∈ slabs, slab.Valid := by
  unfold check
  split <;> simp_all

def donorPrefix (slabs : List Slab) (cut : Fin (slabs.length + 1)) : ℚ :=
  ((slabs.take cut.val).map Slab.donorAmount).sum

def mappedPrefix (slabs : List Slab) (cut : Fin (slabs.length + 1)) : ℚ :=
  ((slabs.take cut.val).map Slab.mappedAmount).sum

/-- At every registered cut, add the local signed volume identities in clock
order. The donor and receiver index types can vary between adjacent slabs. -/
theorem Checked.conserves_signed_prefix {slabs : List Slab} (checked : Checked slabs)
    (cut : Fin (slabs.length + 1)) : mappedPrefix slabs cut = donorPrefix slabs cut := by
  unfold mappedPrefix donorPrefix
  congr 1
  apply List.map_congr_left
  intro slab member
  exact slab.conserves_signed (checked.valid slab (List.mem_of_mem_take member))

#print axioms Slab.conserves_signed
#print axioms check_accepts
#print axioms Checked.conserves_signed_prefix

end GeoLean.Coupling.WaterCarbonSignedPrefix
