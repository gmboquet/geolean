import GeoLean.Geochemistry.ReactiveTransport.TransportError

/-! Conditional bounds for alteration of a fixed volume of sandstone. -/
namespace GeoLean.Geochemistry.ReactiveTransport.MineralReplacement

open GeoLean.Geochemistry.ReactiveTransport.TransportError

/-- Given the calcium coefficient c of a clay with two hydroxyl groups,
Al and Si conservation determine kaolinite and quartz dissolution. -/
theorem reaction {c k q : ℝ} (al : 2*k = 2+2*c) (si : 2*k+q = 4-2*c) :
    k = 1+c ∧ q = 2-4*c ∧ 4*k = 2 + 2*(1+2*c) ∧
    9*k+2*q+3*c = 12+2*c+(1+2*c) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- A limiting reactant bounds total opening even if the reaction rate,
temperature or exposure is uncertain. All volumes use one bulk basis. -/
theorem inventory_ceiling {extent loss gain available ratio : ℝ}
    (stock : loss * extent ≤ available) (growth : 0 ≤ extent)
    (conversion : gain ≤ ratio * loss) (sign : 0 ≤ ratio) :
    gain * extent ≤ ratio * available := by
  calc
    _ ≤ ratio * loss * extent := mul_le_mul_of_nonneg_right conversion growth
    _ = ratio * (loss * extent) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left stock sign

/-- Stoichiometric opening is bounded even allowing the two reference
mineral databases' extremes to vary independently. V is in cm³/mol,
x in moles of new clay per cm³ bulk, with no other solids changing. -/
theorem opening {c k q vCa vK vQ vB x : ℝ}
    (ca : 0.17 ≤ c ∧ c ≤ 0.175)
    (al : 2*k = 2+2*c) (si : 2*k+q = 4-2*c)
    (cal : 36.93 ≤ vCa ∧ vCa ≤ 36.934)
    (kao : 99.34 ≤ vK ∧ vK ≤ 99.52)
    (qtz : 22.68 ≤ vQ ∧ vQ ≤ 22.69)
    (clay : 133.081 ≤ vB ∧ vB ≤ 134.1)
    (growth : 0 ≤ x) (stock : k*vK*x ≤ 0.05) :
    (k*vK + q*vQ + c*vCa - vB)*x ≤ 0.0088 := by
  have hk : 1.17 ≤ k ∧ k ≤ 1.175 := by constructor <;> linarith [ca.1, ca.2]
  have hq : 1.3 ≤ q ∧ q ≤ 1.32 := by constructor <;> linarith [hk.1,hk.2,ca.1,ca.2]
  have hlo := mul_le_mul hk.1 kao.1 (by norm_num) (by linarith [hk.1])
  have hhi := mul_le_mul hk.2 kao.2 (by linarith [kao.1]) (by norm_num)
  have hc := mul_le_mul ca.2 cal.2 (by linarith [cal.1]) (by norm_num)
  have hs := mul_le_mul hq.2 qtz.2 (by linarith [qtz.1]) (by norm_num)
  have h : k*vK + q*vQ + c*vCa - vB ≤ 0.176*(k*vK) := by
    linarith [clay.1]
  exact (inventory_ceiling stock growth h (by norm_num)).trans (by norm_num)

/-- Total carbon including aqueous excess and calcite, under the same
cell reaction. The water released by the clay reaction must also be
included in the hydraulic balance. -/
theorem carrier {p p' c old new n w water carbon : ℝ}
    (h : p'-p + water = w*n)
    (hc : p'*new - p*old + carbon = c*n) :
    (p + w*n - water)*new - p*old + carbon - c*n = 0 := by
  linear_combination hc - new*h

/-- Compare a heat step to constant sub- and supersolutions. The row sum
contains old capacity plus inlet water and the reaction correction. -/
theorem heat_limit {I : Type} [Fintype I] (s : I → ℝ) (g : I → I → ℝ)
    (old new capacity injected ambient reacted : I → ℝ)
    (initial : ∀ i, 0 ≤ old i ∧ old i ≤ 160) (c : ∀ i, 0 < capacity i)
    (w : ∀ i, 0 ≤ injected i) (a : ∀ i, 0 ≤ ambient i)
    (r : ∀ i, 0 ≤ reacted i) (sign : ∀ i j, 0 ≤ g i j)
    (balance : ∀ i, s i = capacity i + injected i + ambient i + reacted i)
    (heat : ∀ i, row s g new i = capacity i * old i + 160 * injected i) :
    ∀ i, 0 ≤ new i ∧ new i ≤ 160 := by
  have pos (i) : 0 < s i := by linarith [balance i,c i,w i,a i,r i]
  have lower := comparison s g (fun _ => 0) new pos sign (by
    intro i
    rw [heat]
    simp only [row,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
    exact add_nonneg (mul_nonneg (c i).le (initial i).1) (by have := w i; positivity))
  have upper := comparison s g new (fun _ => 160) pos sign (by
    intro i
    rw [heat]
    simp only [row,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
    linarith [mul_le_mul_of_nonneg_left (initial i).2 (c i).le,balance i,a i,r i])
  exact fun i => ⟨lower i,upper i⟩

/-- A step with a known positive injected flow and fixed terminal
temperature bound need not be at constant pore volume. -/
theorem heat_row {p p' release opening' change gain outflow inflow : ℝ}
    (volume : p'-p = opening'*change)
    (water : p'-p+outflow-inflow = release*change)
    (heat : gain = p' + (1-p')*0.53 + outflow) :
    gain = p + (1-p)*0.53 + inflow + (release-0.53*opening')*change := by
  linarith


end GeoLean.Geochemistry.ReactiveTransport.MineralReplacement
