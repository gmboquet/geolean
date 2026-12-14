import GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

/-! Gas fractions are on a common molar basis. Pressure units are consistent. -/
namespace GeoLean.Geochemistry.ReactiveTransport.CarbonStorage.NaturalCarbon.ClasticGas

/-- In a unit mole of gas, noncarbon-dioxide components occupy the
remaining fraction. Intersect direct rounding and closure bounds. -/
theorem component_band (x other lo hi a b : ℝ)
    (balance : x + other = 1) (measurement : lo ≤ x ∧ x ≤ hi)
    (remainder : a ≤ other ∧ other ≤ b) :
    max lo (1-b) ≤ x ∧ x ≤ min hi (1-a) :=
  ⟨max_le measurement.1 (by linarith [remainder.2]),
   le_min measurement.2 (by linarith [remainder.1])⟩

/-- Guarantee of twofold agreement on the full independent uncertainty box.
The extremes are necessary as well as sufficient. -/
theorem twofold_iff (pl ph xl xh fl fh : ℝ)
    (p : 0 ≤ pl) (ps : pl ≤ ph) (x : 0 ≤ xl) (xs : xl ≤ xh)
    (fs : fl ≤ fh) :
    (∀ P X F : ℝ, pl ≤ P → P ≤ ph → xl ≤ X → X ≤ xh → fl ≤ F → F ≤ fh →
      F ≤ 2*(P*X) ∧ P*X ≤ 2*F) ↔ fh ≤ 2*(pl*xl) ∧ ph*xh ≤ 2*fl := by
  constructor
  · intro h
    exact ⟨(h pl xl fh le_rfl ps le_rfl xs fs le_rfl).1,
      (h ph xh fl ps le_rfl xs le_rfl le_rfl fs).2⟩
  · intro h P X F hp hp' hx hx' hf hf'
    have hlo := mul_le_mul hp hx x (p.trans hp)
    have hhi := mul_le_mul hp' hx' (x.trans hx) (p.trans ps)
    constructor <;> linarith [h.1,h.2]

/-- A prevalence claim cannot be decided without accounting for censored
or unpaired pools. Counts are in units of distinct pools. -/
theorem strict_prevalence (yes no unresolved n : ℕ)
    (partition : n = yes + no + unresolved) :
    (∀ k : ℕ, k ≤ unresolved → 3*n ≤ 4*(yes+k)) ↔ yes ≥ 3*(no+unresolved) := by
  constructor
  · intro h
    have := h 0 (Nat.zero_le _)
    omega
  · intro h k _
    omega


end GeoLean.Geochemistry.ReactiveTransport.CarbonStorage.NaturalCarbon.ClasticGas
