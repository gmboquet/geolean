import GeoLean.Geochemistry.ReactiveTransport.MineralReplacement

/-! Feldspar alteration with muscovite and kaolinite as the only new
aluminium phases. Positive exports remove an element from the column. -/
namespace GeoLean.Geochemistry.ReactiveTransport.FeldsparBudget

/-- F includes conversion to other feldspar polymorphs with a negative
sign. K, Al and Si conservation fix the aqueous export relationships. -/
theorem transfer {F M Y Q K Al Si : ℝ}
    (k : F = M + K) (al : F = 3*M + 2*Y + Al)
    (si : 3*F = 3*M + 2*Y + Q + Si) :
    K = 2*M + 2*Y + Al ∧ Q = 6*M + 4*Y + 3*Al - Si := by
  constructor <;> linarith

/-- A positive quartz deficit bounds the difference of Si and Al exports. -/
theorem quartz_deficit {F M Y Q Al Si d : ℝ}
    (al : F = 3*M + 2*Y + Al) (si : 3*F = 3*M + 2*Y + Q + Si)
    (gap : Q + d ≤ 6*M + 4*Y) : d ≤ Si - 3*Al := by
  linarith

/-- Available aluminium imposes an independent limit on local mica
formation. Initial and new mineral amounts are bulk percentage points. -/
theorem local_mica {stock mica : ℝ} (available : stock ≤ 10)
    (balance : 3 * (mica / 140.71) ≤ stock / 108.87) :
    mica < 4.31 := by
  norm_num at balance
  field_simp at balance
  linarith

/-- Even two full stroke widths below the plateau, a closed ten percent
feldspar stock requires more aluminium. Amounts are moles per m³. -/
theorem missing_aluminium {stock mica other extra : ℝ} (available : stock ≤ 10)
    (plateau : 5.21 ≤ mica) (nonneg : 0 ≤ other)
    (balance : stock * 10000 / 108.87 + extra = 3 * mica * 10000 / 140.71 + other) :
    192 < extra := by
  norm_num at balance
  field_simp at balance
  linarith

/-- The most generous flow, exposure and initial acid inventory still
limit total reaction in this unbuffered closed-acid model. -/
theorem acid_limit {water q age capacity initial acid : ℝ}
    (volume : water = q*age) (flow : 0 ≤ q ∧ q ≤ 0.5)
    (time : 0 ≤ age ∧ age ≤ 1000000)
    (credit : initial ≤ 350*0.01) (feed : capacity ≤ 0.01)
    (budget : acid ≤ initial + water*capacity) :
    acid ≤ 5003.5 := by
  have hv : 0 ≤ water := by rw [volume]; exact mul_nonneg flow.1 time.1
  have hi := mul_le_mul flow.2 time.2 time.1 (by norm_num)
  have hc := mul_le_mul_of_nonneg_left feed hv
  linarith

/-- A lower bound from the centreline integrals over the common span.
The limits allow one full stroke of vertical uncertainty. -/
theorem acid_demand {M Y span acid : ℝ}
    (mica : 0.7114 ≤ M) (clay : 0.1851 ≤ Y) (length : 950.4 ≤ span)
    (stoich : acid = 2 * span * (M*10000/140.71 + Y*10000/99.52)) :
    131400 < acid := by
  norm_num at stoich
  field_simp at stoich
  have pos : 0 < span := by linarith
  have hm := mul_le_mul_of_nonneg_left mica pos.le
  have hy := mul_le_mul_of_nonneg_left clay pos.le
  linarith

end GeoLean.Geochemistry.ReactiveTransport.FeldsparBudget
