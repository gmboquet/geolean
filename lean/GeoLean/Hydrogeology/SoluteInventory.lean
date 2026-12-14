import GeoLean.Hydrogeology.SoluteTransport

/-! One-step maximum principle for a water-conservative cell. The donors
can include the brine boundary as well as neighboring cells. -/
namespace GeoLean.Hydrogeology.SoluteInventory

theorem cell_maximum {ι : Type*} (donors : Finset ι) (water concentration : ι → ℝ)
    {retained sorption updated old next loss ceiling : ℝ}
    (mobile : 0 ≤ retained) (sites : 0 ≤ sorption)
    (positive : 0 < updated + sorption) (sink : 0 ≤ loss)
    (oldBound : old ≤ ceiling)
    (amount : ∀ i ∈ donors, 0 ≤ water i)
    (incoming : ∀ i ∈ donors, concentration i ≤ ceiling)
    (continuity : updated = retained + ∑ i ∈ donors, water i)
    (balance : (updated + sorption) * next + loss =
      (retained + sorption) * old + ∑ i ∈ donors, water i * concentration i) :
    next ≤ ceiling := by
  have h : ∑ i ∈ donors, water i * concentration i ≤ (∑ i ∈ donors, water i) * ceiling := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (incoming i hi) (amount i hi)
  apply (mul_le_mul_iff_right₀ positive).mp
  linarith only [h, balance, sink, congrArg (fun x => x * ceiling) continuity,
    mul_le_mul_of_nonneg_left oldBound (add_nonneg mobile sites)]

/-- Extent above threshold in a heterogeneous mesh with a storage floor. -/
theorem affected_volume {ι : Type*} (active : Finset ι) (volume storage solute : ι → ℝ)
    {threshold floor inventory : ℝ} (hFloor : 0 < floor) (hThreshold : 0 < threshold)
    (geometry : ∀ i ∈ active, 0 ≤ volume i)
    (capacity : ∀ i ∈ active, floor ≤ storage i)
    (affected : ∀ i ∈ active, threshold ≤ solute i)
    (budget : ∑ i ∈ active, volume i * (storage i * solute i) ≤ inventory) :
    ∑ i ∈ active, volume i ≤ inventory / (floor * threshold) := by
  apply (le_div_iff₀ (mul_pos hFloor hThreshold)).mpr
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) budget
  intro i hi
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (capacity i hi) (affected i hi) hThreshold.le
      (hFloor.le.trans (capacity i hi))) (geometry i hi)

end GeoLean.Hydrogeology.SoluteInventory
